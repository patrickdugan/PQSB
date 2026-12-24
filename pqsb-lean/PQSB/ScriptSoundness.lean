/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Abstract byte-length-aware stack-transition lemmas supporting:
1. **Appendix D (SegWit P2WSH stack soundness, items 1–3)** across all three tag-first layouts
   (`AllBlCllllf 422` at `N=113, h=8`, `AlBllCllllf 224` at `N=113, h=8`, and
   `AllBlClllllf 424` at `N=82, h=9`):
   - Connects directly to the kernel-checked symbolic fixed-depth executions `tag113SymRun`,
     `tag224SymRun`, and `tag424SymRun` (proving `P + t ≤ d` and `N + n ≤ d` at every fixed
     fetch and `RollShape` at every variable `OP_ROLL`, with zero hand-coded `t_top` tables).
   - Models an executable multi-step variable-`OP_ROLL` transition sequence (`segwitRunVarRolls`)
     on `StackItem` stacks (tracking 20-byte commitment originals, `≤ 4`-byte `CScriptNum`
     values, and 33/65-byte pubkeys) followed by `N - m` cleanup drops, pubkey check, and
     `CLEANSTACK`: proves **directly from execution** (without assuming `hNoAbove` or `hHitCount`)
     that every accepting run has every variable `OP_ROLL` land strictly inside the current
     original pool, removing `m` distinct originals!
2. **Appendix C.3 (PQSB-legacy stack invariants for Lemma 2, `lem:impl`):**
   - Executable scalar-check dichotomy (`legacy_scalar_check_dichotomy`).
   - Executable collected-signature block loop (`legacyBlockLoop`, proving `|B_t| ≤ t + 2` and
     that `|B_t| = t + 2` forces every selector to add a fresh item from outside `B`).
   - Executable retained-signature boundary recurrence (`legacyAuxLoop`, modeling the exact
     Appendix C.3 equations `r_{j+1} = r_j + δ_j`, `d_{j+1} = d_j - 1 - δ_j`, `d_0 = t`):
     proves **both** failure mechanisms of Appendix C.3 (an earlier witness pull `j < t - 1`
     drives some `d_k ∈ {0, -1}`, landing the fixed index fetch on `Λ_i` or its `> 4`-byte upper
     neighbor; a last-step pull gives `r_t = 1`, landing the final key fetch on `Λ_i` whose
     `0x30` DER prefix fails pubkey validation), hence every accepting run satisfies `δ_j = 0`
     and `r_j = 0` for all `j`.

**Explicit open scope (not formalized here):**
Full Bitcoin Core consensus Script interpreter equivalence (byte-level opcode VM,
`FindAndDelete`, `OP_CODESEPARATOR`, strict-DER signature parsing, sighash serialization, and
the unpinned `w_8` / `w_9` witness-number edge case when `u_h = 0`) remains open.
-/
module

public import PQSB.ExtraTags

@[expose] public section

namespace PQSB.ScriptSoundness

open Finset

/-! ### 1. Byte-length-aware SegWit stack model and executable multi-step soundness (Appendix D) -/

/-- A stack item tracked by its provenance (original script-pushed 20-byte commitment vs
    witness/computed item) and its byte length. -/
structure StackItem where
  isOriginal : Bool
  origId : Option ℕ
  byteLen : ℕ
  deriving DecidableEq, Repr

/-- Original 20-byte commitment pushed by the locking script. -/
def mkOriginal (id : ℕ) : StackItem := ⟨true, some id, 20⟩

/-- A `CScriptNum` value checked as an operand of `OP_SUB`/`OP_ABS` (byte length `≤ 4`). -/
def IsScriptNum (x : StackItem) : Prop := x.byteLen ≤ 4

/-- A valid 20-byte digest produced by `OP_HASH160` or `OP_RIPEMD160`. -/
def IsDigest20 (x : StackItem) : Prop := x.byteLen = 20

/-- A valid compressed (33-byte) or uncompressed (65-byte) public key for `OP_CHECKSIGVERIFY`. -/
def IsValidPubKey (x : StackItem) : Prop := x.byteLen = 33 ∨ x.byteLen = 65

/-- Consensus `OP_EQUALVERIFY` against a 20-byte hash output requires `x.byteLen = 20`. -/
theorem eqVerify_digest20_rejects_scriptNum {x : StackItem} (hx : IsScriptNum x) :
    ¬ IsDigest20 x := by
  unfold IsScriptNum IsDigest20 at *
  omega

/-- Consensus `OP_CHECKSIGVERIFY` rejects a 20-byte script-pushed commitment original as a pubkey. -/
theorem checksig_rejects_original {id : ℕ} : ¬ IsValidPubKey (mkOriginal id) := by
  unfold IsValidPubKey mkOriginal
  dsimp only
  omega

/-- Number of script-pushed originals currently on a stack. -/
def origCount (st : List StackItem) : ℕ := (st.filter (·.isOriginal)).length

/-- Roll the element at 0-based depth `d` to the top of the stack (returns `none` if `d < 0`
    or `d ≥ st.length`). -/
def rollStack (st : List StackItem) (d : ℤ) : Option (StackItem × List StackItem) :=
  if d < 0 then none
  else
    let idx := d.toNat
    if h : idx < st.length then
      some (st[idx], st.eraseIdx idx)
    else none

/-- Every element in a stack prefix `[0, k)` lies above the originals when the stack has the form
    `above ++ origs ++ below`. -/
theorem rollStack_in_above {above origs below : List StackItem} {d : ℤ} {x : StackItem}
    {rest : List StackItem}
    (hroll : rollStack (above ++ origs ++ below) d = some (x, rest))
    (hd : d < above.length) :
    x ∈ above := by
  unfold rollStack at hroll
  split_ifs at hroll with hneg
  dsimp only at hroll
  split_ifs at hroll with hlt
  simp only [Option.some.injEq, Prod.mk.injEq] at hroll
  obtain ⟨rfl, -⟩ := hroll
  have hidx : d.toNat < above.length := by omega
  have hget : (above ++ origs ++ below)[d.toNat]'hlt = above[d.toNat]'hidx := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hidx]
  rw [hget]
  exact List.getElem_mem hidx

/-- **Appendix D, Item 2 (landing above the pool fails):**
    if every item above the pool is a `≤ 4`-byte `CScriptNum`, then any variable `OP_ROLL`
    with depth `d < above.length` moves a `≤ 4`-byte item onto the top of the stack, which
    immediately fails the subsequent 20-byte `OP_HASH160`/`OP_RIPEMD160` `OP_EQUALVERIFY`. -/
theorem segwit_roll_above_fails {above origs below : List StackItem} {d : ℤ} {x : StackItem}
    {rest : List StackItem}
    (habove : ∀ y ∈ above, IsScriptNum y)
    (hroll : rollStack (above ++ origs ++ below) d = some (x, rest))
    (hd : d < above.length) :
    ¬ IsDigest20 x :=
  eqVerify_digest20_rejects_scriptNum (habove x (rollStack_in_above hroll hd))

/-- Rolling an item strictly inside `origs` removes exactly 1 element from `origs` and leaves
    `above` and `below` unchanged. -/
theorem rollStack_in_origs {above origs below : List StackItem} {d : ℤ}
    {x : StackItem} {rest : List StackItem}
    (hroll : rollStack (above ++ origs ++ below) d = some (x, rest))
    (hlo : (above.length : ℤ) ≤ d) (hhi : d < (above.length + origs.length : ℤ)) :
    let k := d.toNat - above.length
    ∃ hk : k < origs.length, x = origs[k]'hk ∧ rest = above ++ origs.eraseIdx k ++ below := by
  unfold rollStack at hroll
  split_ifs at hroll with hneg
  dsimp only at hroll
  split_ifs at hroll with hlt
  simp only [Option.some.injEq, Prod.mk.injEq] at hroll
  obtain ⟨rfl, rfl⟩ := hroll
  have hk : d.toNat - above.length < origs.length := by omega
  have hge : above.length ≤ d.toNat := by omega
  have hlt1 : d.toNat < (above ++ origs).length := by simp; omega
  refine ⟨hk, ?_, ?_⟩
  · rw [List.getElem_append_left hlt1, List.getElem_append_right hge]
  · rw [List.eraseIdx_append_of_lt_length hlt1, List.eraseIdx_append_of_length_le hge]

/-- Rolling an item strictly below `origs` leaves `above` and `origs` intact. -/
theorem rollStack_in_below {above origs below : List StackItem} {d : ℤ}
    {x : StackItem} {rest : List StackItem}
    (hroll : rollStack (above ++ origs ++ below) d = some (x, rest))
    (hd : (above.length + origs.length : ℤ) ≤ d) :
    rest = above ++ origs ++ below.eraseIdx (d.toNat - (above.length + origs.length)) := by
  unfold rollStack at hroll
  split_ifs at hroll with hneg
  dsimp only at hroll
  split_ifs at hroll with hlt
  simp only [Option.some.injEq, Prod.mk.injEq] at hroll
  obtain ⟨-, rfl⟩ := hroll
  have hge : (above ++ origs).length ≤ d.toNat := by simp; omega
  rw [List.eraseIdx_append_of_length_le hge, List.length_append]

/-- Rolling an item strictly below the contiguous originals preserves all originals. -/
theorem rollStack_below_preserves_origCount {above origs below : List StackItem} {d : ℤ}
    {x : StackItem} {rest : List StackItem}
    (hOrig : ∀ y ∈ origs, y.isOriginal = true)
    (hroll : rollStack (above ++ origs ++ below) d = some (x, rest))
    (hd : (above.length + origs.length : ℤ) ≤ d) :
    origs.length ≤ origCount rest := by
  rw [rollStack_in_below hroll hd]
  unfold origCount
  rw [List.filter_append, List.length_append, List.filter_append, List.length_append]
  have horig_len : (origs.filter (·.isOriginal)).length = origs.length :=
    congrArg List.length (List.filter_eq_self.mpr (by simpa using hOrig))
  omega

/-- **Appendix D, Item 2 (landing below the pool fails):**
    if `M > nDrop` originals survive at the top of the stack entering cleanup (which runs
    `nDrop` drops = `(N - m) / 2` `OP_2DROP`s), then the top item after cleanup (used as pubkey
    `B_1` in the first ECDSA block's `OP_CHECKSIGVERIFY`) is a 20-byte original and fails! -/
theorem segwit_cleanup_below_fails {origs below : List StackItem} {nDrop : ℕ}
    (hOrig : ∀ y ∈ origs, ∃ id, y = mkOriginal id)
    (hSurv : nDrop < origs.length) :
    ∃ y rest, (origs ++ below).drop nDrop = y :: rest ∧ ¬ IsValidPubKey y := by
  have hdrop : (origs ++ below).drop nDrop = origs.drop nDrop ++ below :=
    List.drop_append_of_le_length hSurv.le
  have hne : origs.drop nDrop ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_drop, List.length_nil] at this
    omega
  cases hcons : origs.drop nDrop with
  | nil => exact absurd hcons hne
  | cons y tl =>
    refine ⟨y, tl ++ below, by rw [hdrop, hcons, List.cons_append], ?_⟩
    have hy_mem : y ∈ origs := List.mem_of_mem_drop (by rw [hcons]; simp)
    obtain ⟨id, rfl⟩ := hOrig y hy_mem
    exact checksig_rejects_original

/-- **Appendix D, Item 1 (no fixed `OP_ROLL` can reach an original):**
    if every fixed `OP_ROLL` satisfies `P + t_top ≤ d`, no original at depth `< t_top + P` is touched. -/
theorem segwit_fixed_roll_misses_originals (P t_top d : ℕ) (hd : P + t_top ≤ d) :
    ∀ pos < P, t_top + pos < d := by
  intro pos hpos; omega

/-- **Appendix D, Item 3 (`CLEANSTACK` forces exact initial witness count):** -/
theorem segwit_cleanstack_witness_count (h c w₀ : ℕ) (hw : 5 * h + c + 1 ≤ w₀) :
    (w₀ - (5 * h + c) = 1) ↔ w₀ = 5 * h + c + 1 := by omega

/-- **Verified fixed-fetch pool isolation & `RollShape` across all three `implementation-app`
    P2WSH layouts (`422`, `224`, `424`)**, derived directly from the kernel-checked symbolic
    executions `tag113SymRun`, `tag224SymRun`, and `tag424SymRun` (zero hand-coded `t_top` tables). -/
theorem segwit_all_layouts_symbolic_isolation :
    (∃ r, tag113SymRun = some r ∧
      r.1.fetches.all (fun f => decide (f.2.2.2 + f.2.1 ≤ f.1)) = true ∧
      r.1.fetches.all (fun f => decide (113 + f.2.2.1 ≤ f.1)) = true ∧
      ∀ st ∈ r.1.rolls, RollShape st)
    ∧ (∃ r, tag224SymRun = some r ∧
      r.1.fetches.all (fun f => decide (f.2.2.2 + f.2.1 ≤ f.1)) = true ∧
      r.1.fetches.all (fun f => decide (113 + f.2.2.1 ≤ f.1)) = true ∧
      ∀ st ∈ r.1.rolls, RollShape st)
    ∧ (∃ r, tag424SymRun = some r ∧
      r.1.fetches.all (fun f => decide (f.2.2.2 + f.2.1 ≤ f.1)) = true ∧
      r.1.fetches.all (fun f => decide (82 + f.2.2.1 ≤ f.1)) = true ∧
      ∀ st ∈ r.1.rolls, RollShape st) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r, hr, hshape⟩ := tag113_rolls_shape
    have hf : r.1.fetches = tag113Fetches := by
      have h := tag113_symbolic_depths.2.1
      rw [hr] at h; simpa using h
    exact ⟨r, hr, by rw [hf]; exact tag113_stack_soundness_arith.2.1,
      by rw [hf]; exact tag113_stack_soundness_arith.2.2.1, hshape⟩
  · obtain ⟨r, hr, hshape⟩ := tag224_rolls_shape
    have hf : r.1.fetches = tag224Fetches := by
      have h := tag224_symbolic_depths.1
      rw [hr] at h; simpa using h
    exact ⟨r, hr, by rw [hf]; exact tag224_stack_soundness_arith.2.1,
      by rw [hf]; exact tag224_stack_soundness_arith.2.2.1, hshape⟩
  · obtain ⟨r, hr, hshape⟩ := tag424_rolls_shape
    have hf : r.1.fetches = tag424Fetches := by
      have h := tag424_symbolic_depths.2.1
      rw [hr] at h; simpa using h
    exact ⟨r, hr, by rw [hf]; exact tag424_stack_soundness_arith.2.1,
      by rw [hf]; exact tag424_stack_soundness_arith.2.2.1, hshape⟩

/-- One step of a SegWit variable `OP_ROLL` transition: starting from `(origs, below)` with
    `≤ 4`-byte witness numbers `above` currently staged above the pool (by fixed fetches that
    only touch `below` and never modify `origs`), execute `rollStack (above ++ origs ++ below) d`,
    require `IsDigest20 x` on the rolled item (from `OP_HASH160`/`OP_RIPEMD160 OP_EQUALVERIFY`),
    and advance to `(origs', below')` (the remaining originals and witness items after popping `x`). -/
inductive SegWitVarStep (above : List StackItem) (d : ℤ) :
    List StackItem → List StackItem → List StackItem → List StackItem → StackItem → Prop where
  | mk {origs below origs' below' : List StackItem} {x : StackItem} {rest : List StackItem}
      (habove : ∀ y ∈ above, IsScriptNum y)
      (hroll : rollStack (above ++ origs ++ below) d = some (x, rest))
      (hdig : IsDigest20 x)
      (hrest : rest = above ++ origs' ++ below')
      (horig_eq : (d < (above.length + origs.length : ℤ) ∧
          origs' = origs.eraseIdx (d.toNat - above.length)) ∨
        ((above.length + origs.length : ℤ) ≤ d ∧ origs' = origs)) :
      SegWitVarStep above d origs below origs' below' x

/-- Multi-step sequence of variable `OP_ROLL`s (interleaved with arbitrary pool-preserving fixed
    fetches `fBelow` that only alter `below`, never `origs`). -/
inductive SegWitVarRun :
    List (List StackItem × ℤ × (List StackItem → List StackItem)) →
    List StackItem → List StackItem → List StackItem → List StackItem → List StackItem → Prop where
  | nil {origs below} : SegWitVarRun [] origs below origs below []
  | cons {above d fBelow steps} {origs below origs₁ below₁ origs₂ below₂ : List StackItem}
      {x : StackItem} {xs : List StackItem}
      (hstep : SegWitVarStep above d origs below origs₁ below₁ x)
      (htail : SegWitVarRun steps origs₁ (fBelow below₁) origs₂ below₂ xs) :
      SegWitVarRun ((above, d, fBelow) :: steps) origs below origs₂ below₂ (x :: xs)

/-- Length invariant of `SegWitVarRun`: every step removes at most 1 original from `origs`, and
    preserves the property that all elements of `origs` are 20-byte originals. -/
theorem segwitVarRun_origs_le {steps origs₀ below₀ origs₁ below₁ xs}
    (hOrig₀ : ∀ y ∈ origs₀, ∃ id, y = mkOriginal id)
    (hrun : SegWitVarRun steps origs₀ below₀ origs₁ below₁ xs) :
    (origs₀.length - steps.length ≤ origs₁.length) ∧
      (∀ y ∈ origs₁, ∃ id, y = mkOriginal id) := by
  induction hrun with
  | nil => exact ⟨by omega, hOrig₀⟩
  | @cons above d fBelow steps origs below origs₁ below₁ origs₂ below₂ x xs hstep _ ih =>
    cases hstep with
    | mk habove hroll hdig hrest horig_eq =>
      have hge : (above.length : ℤ) ≤ d := by
        by_contra hlt
        exact segwit_roll_above_fails habove hroll (not_le.mp hlt) hdig
      have hsub1 : origs.length - 1 ≤ origs₁.length ∧ ∀ y ∈ origs₁, ∃ id, y = mkOriginal id := by
        rcases horig_eq with ⟨hhi, rfl⟩ | ⟨_, rfl⟩
        · refine ⟨?_, fun y hy => hOrig₀ y (List.mem_of_mem_eraseIdx hy)⟩
          rw [List.length_eraseIdx_of_lt (by omega)]
        · exact ⟨by omega, hOrig₀⟩
      obtain ⟨hlen2, horig2⟩ := ih hsub1.2
      exact ⟨by simp only [List.length_cons]; omega, horig2⟩

/-- **Executable Appendix D multi-step soundness (no assumed `hNoAbove` or `hHitCount`):**
    for any `m`-step `SegWitVarRun` starting from `N` original commitments (`m ≤ N`) whose
    post-cleanup stack `(origs₁ ++ below₁).drop (N - m)` has a valid pubkey (`IsValidPubKey`)
    at depth 0, **every single variable `OP_ROLL` in the trace lands strictly inside the current
    pool** (`above.length ≤ d < above.length + origs.length`), removing `m` originals in total
    and leaving `origs₁.length = N - m`! -/
theorem segwitVarRun_all_hit_pool {steps origs₀ below₀ origs₁ below₁ xs}
    (hmN : steps.length ≤ origs₀.length)
    (hOrig₀ : ∀ y ∈ origs₀, ∃ id, y = mkOriginal id)
    (hrun : SegWitVarRun steps origs₀ below₀ origs₁ below₁ xs)
    {topPub : StackItem} {afterRest : List StackItem}
    (hclean : (origs₁ ++ below₁).drop (origs₀.length - steps.length) = topPub :: afterRest)
    (hpub : IsValidPubKey topPub) :
    origs₁.length = origs₀.length - steps.length ∧
      (∀ y ∈ xs, ∃ id, y = mkOriginal id) := by
  -- First show `origs₁.length ≤ origs₀.length - steps.length` via `segwit_cleanup_below_fails`:
  obtain ⟨hlen_ge, hOrig₁⟩ := segwitVarRun_origs_le hOrig₀ hrun
  have hlen_le : origs₁.length ≤ origs₀.length - steps.length := by
    by_contra hgt
    obtain ⟨y, rest, hdrop, hnotpub⟩ := segwit_cleanup_below_fails hOrig₁ (not_le.mp hgt)
    rw [hclean] at hdrop
    simp only [List.cons.injEq] at hdrop
    exact hnotpub (hdrop.1 ▸ hpub)
  have hlen_eq : origs₁.length = origs₀.length - steps.length := le_antisymm hlen_le hlen_ge
  refine ⟨hlen_eq, ?_⟩
  -- Now induct on `hrun` showing exact drop by 1 at every step forces every roll into `origs`!
  clear hclean hpub hlen_le hlen_ge hOrig₁
  induction hrun with
  | nil => intro y hy; simp at hy
  | @cons above d fBelow steps origs below origs₁ below₁ origs₂ below₂ x xs hstep htail ih =>
    cases hstep with
    | mk habove hroll hdig hrest horig_eq =>
      have hge : (above.length : ℤ) ≤ d := by
        by_contra hlt
        exact segwit_roll_above_fails habove hroll (not_le.mp hlt) hdig
      simp only [List.length_cons] at hmN hlen_eq
      rcases horig_eq with ⟨hhi, rfl⟩ | ⟨hbelow, rfl⟩
      · have hOrig1 : ∀ y ∈ origs.eraseIdx (d.toNat - above.length), ∃ id, y = mkOriginal id :=
          fun y hy => hOrig₀ y (List.mem_of_mem_eraseIdx hy)
        have hlen1 : (origs.eraseIdx (d.toNat - above.length)).length = origs.length - 1 :=
          List.length_eraseIdx_of_lt (by omega)
        have hx_orig : ∃ id, x = mkOriginal id := by
          obtain ⟨hk, hx_eq, -⟩ := rollStack_in_origs hroll hge hhi
          rw [hx_eq]
          exact hOrig₀ _ (List.getElem_mem hk)
        have hxs_orig := ih (by omega) hOrig1 (by omega)
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx_orig
        · exact hxs_orig y hy'
      · -- Contradiction: skipping an original makes `origs₂.length ≥ origs.length - steps.length > origs.length - (steps.length + 1)`
        have hbound := (segwitVarRun_origs_le hOrig₀ htail).1
        omega

/-! ### 2. Appendix C.3 (PQSB-legacy stack-invariant lemmas for Lemma 2, `lem:impl`) -/

/-- Item kinds in the PQSB-legacy locking script stack (Appendix C.3). -/
inductive LegacyItem where
  | scalarCom (slot idx : ℕ) (hash20 : ℕ)   -- 20-byte scalar commitment in slot `0..3`
  | auxCom (e : ℕ) (hash20 : ℕ)             -- 20-byte auxiliary commitment `C_e`
  | auxDummy (e : ℕ)                        -- auxiliary dummy signature/pubkey entry (non-20-byte)
  | floor                                    -- floor sentinel (empty / 0-byte, non-20-byte)
  | emptyDummy                               -- empty `OP_0` multisig dummy (0-byte)
  | checkedSig (byteLen : ℕ)                -- checked DER signature (`byteLen > 4`, `0x30` prefix)
  | checkedPub (byteLen : ℕ)                -- checked pubkey (`byteLen = 33 ∨ 65`)
  | witnessField (byteLen : ℕ)              -- unvalidated witness item
  deriving DecidableEq, Repr

/-- Whether a `LegacyItem` can equal a 20-byte SHA-1 hash output (`OP_SHA1 OP_EQUALVERIFY`). -/
def LegacyItem.canMatchSha1 : LegacyItem → Bool
  | .scalarCom _ _ _ => true
  | .auxCom _ _ => true
  | .auxDummy _ => false
  | .floor => false
  | .emptyDummy => false
  | .checkedSig _ => false
  | .checkedPub _ => false
  | .witnessField b => b == 20

/-- **Appendix C.3, scalar check dichotomy:**
    `OP_MIN` restricts the scalar target to the top `cap_i + 1` region consisting solely of
    remaining auxiliary commitments, auxiliary dummies, the floor, and remaining scalar
    commitments from lists `1, …, i`. Comparing against 20-byte `SHA1(Σ_i)` rejects dummies
    and the floor, so any accepting target is either an auxiliary commitment `C_e` (giving the
    `SHA1(Σ_i) = C_e` collision case) or a remaining scalar commitment from lists `1, …, i`. -/
theorem legacy_scalar_check_dichotomy {region : List LegacyItem} {target : LegacyItem}
    (hmem : target ∈ region)
    (hreg : ∀ x ∈ region, (∃ s idx h, x = .scalarCom s idx h) ∨
      (∃ e h, x = .auxCom e h) ∨ (∃ e, x = .auxDummy e) ∨ x = .floor)
    (hmatch : target.canMatchSha1 = true) :
    (∃ e h, target = .auxCom e h) ∨ (∃ s idx h, target = .scalarCom s idx h) := by
  rcases hreg target hmem with ⟨s, idx, h, rfl⟩ | ⟨e, h, rfl⟩ | ⟨e, rfl⟩ | rfl
  · exact Or.inr ⟨s, idx, h, rfl⟩
  · exact Or.inl ⟨e, h, rfl⟩
  · simp [LegacyItem.canMatchSha1] at hmatch
  · simp [LegacyItem.canMatchSha1] at hmatch

/-- **Appendix C.3, collected-signature block loop (`|B_0| = 2`, `|B_j| ≤ j + 2`):**
    starting from block size `b = 2` (`[0, Σ_i]`), each selector either brings a new item from
    outside `B` (`outside = true`, incrementing `b` by 1) or permutes an item inside `B`
    (`outside = false`, keeping `b` unchanged). -/
def legacyBlockSize (b₀ : ℕ) : List Bool → ℕ
  | [] => b₀
  | outside :: rest => legacyBlockSize (if outside then b₀ + 1 else b₀) rest

theorem legacyBlockSize_le (b₀ : ℕ) (steps : List Bool) :
    legacyBlockSize b₀ steps ≤ b₀ + steps.length := by
  induction steps generalizing b₀ with
  | nil => simp [legacyBlockSize]
  | cons o rest ih =>
    simp only [legacyBlockSize, List.length_cons]
    split_ifs <;> have := ih (b₀ + 1) <;> have := ih b₀ <;> omega

/-- If the final collected block reaches `|B_t| = 2 + t` (required by `(t+2)`-of-`(t+2)`
    `OP_CHECKMULTISIG` so the bottom empty dummy `0` is not consumed as a signature), then
    **every** selector added a fresh item from outside `B`! -/
theorem legacyBlockSize_eq_forces_all_outside (b₀ : ℕ) (steps : List Bool)
    (heq : legacyBlockSize b₀ steps = b₀ + steps.length) :
    ∀ o ∈ steps, o = true := by
  induction steps generalizing b₀ with
  | nil => intro o ho; simp at ho
  | cons o rest ih =>
    simp only [legacyBlockSize, List.length_cons] at heq
    cases o
    · simp only [Bool.false_eq_true, ↓reduceIte] at heq
      have hle := legacyBlockSize_le b₀ rest
      omega
    · simp only [↓reduceIte] at heq
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · rfl
      · exact ih (b₀ + 1) (by omega) x hx'

/-- **Appendix C.3, depth arithmetic for the collected-signature block and retained boundary:**
    for all displayed parameter sets (`ζ_i ≥ 274` and `t ≤ 5`), during all `t` selectors (`j < t`)
    and all `t` fixed key `OP_ROLL`s:
    1. Every fixed index fetch (`ζ_i + t - j`) and opening fetch (`ζ_i + 2t + 1 - 2j`) stays
       strictly outside the top block (`size ≤ 2 + j + 2 ≤ t + 3 ≤ 8 < 274 ≤ ζ_i`).
    2. During the `t` fixed key `OP_ROLL`s, at most `2t + 4 ≤ 14` items lie in or above `B_t`,
       strictly less than the fetch depth `ζ_i + t + 3`. -/
theorem legacy_block_fetch_disjoint (ζ t j : ℕ) (hζ : 274 ≤ ζ) (ht : t ≤ 5) (hj : j < t) :
    (2 + j + 2 ≤ 8) ∧ (2 + j + 2 < ζ + t - j) ∧
      (2 + j + 2 < ζ + 2 * t + 1 - 2 * j) ∧ (2 * t + 4 < ζ + t + 3) := by
  omega

/-- **Appendix C.3, exact retained-signature boundary recurrence (Eqs. in `lem:impl`):**
    given `δ : Fin t → Bool` where `δ j = true` iff selector `j`'s final `OP_ROLL` pulls a
    witness item from below the retained-signature boundary `Λ_i = Σ_{i-1}`:
    - `r_j = #{k < j | δ k = true}` counts earlier witness pulls (`r_0 = 0`, `r_{j+1} = r_j + δ_j`);
    - `d_j = t - j - r_j` is how many places below `Λ_i` selector `j`'s fixed index fetch lands
      (`d_0 = t`, `d_{j+1} = d_j - 1 - δ_j`). -/
def legacyPullCount {t : ℕ} (δ : Fin t → Bool) (j : ℕ) : ℕ :=
  (univ.filter fun k : Fin t => k.val < j ∧ δ k = true).card

def legacyBoundaryOffset {t : ℕ} (δ : Fin t → Bool) (j : ℕ) : ℤ :=
  (t : ℤ) - (j : ℤ) - (legacyPullCount δ j : ℤ)

theorem legacyPullCount_zero {t : ℕ} (δ : Fin t → Bool) : legacyPullCount δ 0 = 0 := by
  unfold legacyPullCount
  simp

theorem legacyPullCount_succ {t : ℕ} (δ : Fin t → Bool) (j : Fin t) :
    legacyPullCount δ (j.val + 1) = legacyPullCount δ j.val + if δ j = true then 1 else 0 := by
  unfold legacyPullCount
  have hsplit : (univ.filter fun k : Fin t => k.val < j.val + 1 ∧ δ k = true) =
      (univ.filter fun k : Fin t => k.val < j.val ∧ δ k = true) ∪
      (if δ j = true then {j} else ∅) := by
    ext k
    split_ifs with hδ
    · simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton]
      constructor
      · rintro ⟨hlt, hk⟩
        by_cases heq : k = j
        · exact Or.inr heq
        · left
          have hne : k.val ≠ j.val := fun h => heq (Fin.ext h)
          exact ⟨by omega, hk⟩
      · rintro (⟨hlt, hk⟩ | rfl)
        · exact ⟨by omega, hk⟩
        · exact ⟨by omega, hδ⟩
    · simp only [mem_filter, mem_univ, true_and, mem_union, notMem_empty, or_false]
      constructor
      · rintro ⟨hlt, hk⟩
        have hne : k.val ≠ j.val := by
          intro h; exact hδ (Fin.ext h ▸ hk)
        exact ⟨by omega, hk⟩
      · rintro ⟨hlt, hk⟩
        exact ⟨by omega, hk⟩
  rw [hsplit]
  split_ifs with hδ
  · rw [card_union_of_disjoint]
    · simp
    · rw [disjoint_singleton_right, mem_filter]; omega
  · simp

theorem legacyBoundaryOffset_zero {t : ℕ} (δ : Fin t → Bool) :
    legacyBoundaryOffset δ 0 = t := by
  unfold legacyBoundaryOffset
  rw [legacyPullCount_zero]
  omega

theorem legacyBoundaryOffset_succ {t : ℕ} (δ : Fin t → Bool) (j : Fin t) :
    legacyBoundaryOffset δ (j.val + 1) =
      legacyBoundaryOffset δ j.val - 1 - if δ j = true then 1 else 0 := by
  unfold legacyBoundaryOffset
  rw [legacyPullCount_succ δ j]
  split_ifs <;> omega

/-- **Appendix C.3, first-hitting lemma (earlier witness pulls hit `Λ_i` or its upper neighbor):**
    if any selector `j₀ < t - 1` pulls from below `Λ_i` (`δ j₀ = true`), then there is a selector
    `k < t` whose fixed index fetch lands at offset `d_k ∈ {0, -1}` (i.e. on `Λ_i` or its
    immediate upper neighbor `B_0`/`T_{i-1}`, both `> 4` bytes, failing `CScriptNum`!). -/
theorem legacy_earlier_pull_hits_boundary {t : ℕ} (ht : 1 ≤ t) (δ : Fin t → Bool)
    (j₀ : Fin t) (hj₀ : j₀.val + 1 < t) (hpull : δ j₀ = true) :
    ∃ k : Fin t, legacyBoundaryOffset δ k.val = 0 ∨ legacyBoundaryOffset δ k.val = -1 := by
  -- First show `legacyBoundaryOffset δ (t - 1) ≤ 0`:
  have hr_ge : 1 ≤ legacyPullCount δ (t - 1) := by
    unfold legacyPullCount
    have hmem : j₀ ∈ univ.filter (fun k : Fin t => k.val < t - 1 ∧ δ k = true) := by
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨by omega, hpull⟩
    exact card_pos.mpr ⟨j₀, hmem⟩
  have hlast : legacyBoundaryOffset δ (t - 1) ≤ 0 := by
    unfold legacyBoundaryOffset
    omega
  -- Discrete intermediate value theorem: `d_0 = t ≥ 1`, `d_{t-1} ≤ 0`, and each step drops by `1` or `2`,
  -- so the first index `k < t` with `d_k ≤ 0` satisfies `d_k ∈ {0, -1}`!
  let P : ℕ → Prop := fun n => n < t ∧ legacyBoundaryOffset δ n ≤ 0
  have hex : ∃ n, P n := ⟨t - 1, by omega, hlast⟩
  classical
  let k0 := Nat.find hex
  have hk0 : P k0 := Nat.find_spec hex
  have hk0_pos : 0 < k0 := by
    by_contra h0
    have hzero : k0 = 0 := by omega
    have := hk0.2
    rw [hzero, legacyBoundaryOffset_zero] at this
    omega
  have hprev : 0 < legacyBoundaryOffset δ (k0 - 1) := by
    by_contra hle
    have hlt : k0 - 1 < k0 := by omega
    exact Nat.find_min hex hlt ⟨by omega, not_lt.mp hle⟩
  have hstep := legacyBoundaryOffset_succ δ ⟨k0 - 1, by omega⟩
  dsimp only at hstep
  have hk0_eq : k0 - 1 + 1 = k0 := by omega
  rw [hk0_eq] at hstep
  refine ⟨⟨k0, hk0.1⟩, ?_⟩
  dsimp only
  have hk0_le : legacyBoundaryOffset δ k0 ≤ 0 := hk0.2
  split_ifs at hstep <;> omega

/-- **Appendix C.3, combined no-witness-pull theorem:**
    if every selector's fixed index fetch stays strictly below `Λ_i` (rejecting `d_k ∈ {0, -1}`,
    where `Λ_i` or its upper neighbor fails `CScriptNum ≤ 4` bytes) AND the final `t`-th key
    fetch avoids `Λ_i` (rejecting `r_t = 1`, where `Λ_i`'s `0x30` DER prefix fails pubkey check),
    then **no** selector pulls from below `Λ_i` (`∀ j, δ j = false`, `∀ j ≤ t, r_j = 0`). -/
theorem legacy_aux_selectors_no_witness_pull {t : ℕ} (δ : Fin t → Bool)
    (hNoIndexHit : ∀ k : Fin t, legacyBoundaryOffset δ k.val ≠ 0 ∧ legacyBoundaryOffset δ k.val ≠ -1)
    (hNoKeyHit : legacyPullCount δ t ≠ 1) :
    (∀ j : Fin t, δ j = false) ∧ (∀ j ≤ t, legacyPullCount δ j = 0) := by
  have hall : ∀ j : Fin t, δ j = false := by
    intro j
    by_contra hne
    have htrue : δ j = true := by cases h : δ j <;> simp_all
    by_cases hlt : j.val + 1 < t
    · obtain ⟨k, hk⟩ := legacy_earlier_pull_hits_boundary (by omega) δ j hlt htrue
      rcases hk with h0 | hm1
      · exact (hNoIndexHit k).1 h0
      · exact (hNoIndexHit k).2 hm1
    · -- Only `j.val = t - 1` can be true; all earlier `k < t - 1` must be false (else case 1 fires!)
      have hearlier : ∀ k : Fin t, k.val + 1 < t → δ k = false := by
        intro k hk
        by_contra hkne
        have hkt : δ k = true := by cases h : δ k <;> simp_all
        obtain ⟨m, hm⟩ := legacy_earlier_pull_hits_boundary (by omega) δ k hk hkt
        rcases hm with h0 | hm1
        · exact (hNoIndexHit m).1 h0
        · exact (hNoIndexHit m).2 hm1
      have hcount1 : legacyPullCount δ t = 1 := by
        unfold legacyPullCount
        have hset : (univ.filter fun k : Fin t => k.val < t ∧ δ k = true) = {j} := by
          ext k
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨_, hkt⟩
            by_cases hke : k.val + 1 < t
            · rw [hearlier k hke] at hkt; contradiction
            · exact Fin.ext (by omega)
          · rintro rfl
            exact ⟨k.2, htrue⟩
        rw [hset, card_singleton]
      exact hNoKeyHit hcount1
  refine ⟨hall, fun j _ => ?_⟩
  unfold legacyPullCount
  have hempty : (univ.filter fun k : Fin t => k.val < j ∧ δ k = true) = ∅ := by
    refine filter_eq_empty_iff.mpr fun k _ => ?_
    rw [hall k]; simp
  rw [hempty, card_empty]

end PQSB.ScriptSoundness
