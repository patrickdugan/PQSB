import Introspection.Malleable.HashChain
import Introspection.Script.Unbounded

/-! Concrete end-to-end protocol instantiations of Construction 2 (`Introspection.Script`),
    stitching together:
    - **Proposition 1 (`Introspection.Malleable.HashChain`):** unmodified multi-link hash-chain
      commit-and-reveal base signature (`d = 1` for PQSB-segwit two-link chains; `d = 2` for
      4-slot PQSB-legacy three-link chains, parameterized over general `d`),
    - **Bucketed disjoint scalar key generation (`bucketSecrets`):** models PQSB §5.2.1 where
      each entry draws its secret independently from its own disjoint bucket of size `|B|`,
      giving both strict injectivity (`Function.Injective x`) and `GuessBound` with `ε = |B|⁻¹`,
    - **Secret-dependent acceptance predicates (`A : ... → X → Finset C`, `A_adv : ... → X → Finset C`):**
      `checkRaw` explicitly extracts the revealed root secrets `x : X` from the base signature's
      depth-`0` openings, and the simulators request the base scalar openings *before* mapping
      uniform coins into the opened secrets' acceptance sets,
    - **Proposition 3 (`SimOne` and `SimSubset`):** exact `ProbComp` search simulators with
      `Qs = 0` queries to `H`, achieving `Γ = 1` for PQSB-segwit (`SimOne`) and
      `Γ = ∏ i, Γ_slot i` for PQSB-legacy (`SimSubset` with slot-factor multiplication over a
      shared `K`-element auxiliary commitment pool `auxPool`),
    - **Arrangement-capped `ForgerBound`:**
      - PQSB-segwit: `α = μ · (∏ ℓ, a_adv ℓ) / |C|^h` (`μ = 1` or `2` for pinned layouts such as
        the 113-commitment `h = 8, c = 3` lock, or `μ = h!` without pins),
      - PQSB-legacy: `μ = 1` proved directly from `HashChain` forward-derivation soundness +
        disjoint scalar index sets (`scalar_selection_fixed`) + depth-ordered pairwise-disjoint
        subsets of a single shared `K`-element `auxPool` (`aux_selection_fixed`, matching §6.2.2
        with `N = (∑ |I_i|) + K`, e.g. `356` rather than one commitment per candidate subset),
        giving `α = ∏ i, a_adv i / |C|`,
    - **Theorem 2 (`unforgeable_uniform` and `unforgeable_unbounded`):** finite-cap `T ≥ 1`
      and genuine unbounded `T → ∞` (eliminating `B₂`) end-to-end one-time unforgeability bounds,
      both for duplicate-commitment-rejecting verification (`constructionInj`) and unrestricted
      verification (`constructionRaw`, adding only the keygen chain-collision bound
      `(d + 1) · (N choose 2) / |V|`), plus honest completeness theorems and small non-vacuous
      finite sanity fixtures (`SanityFixtures`).

    **Explicit modeling boundaries & open items:**
    - *PQSB-segwit challenges:* `SegWitParams` models independent `Fin h → C` challenges (the
      ideal distance-predicate / independent-challenge abstraction); the chained `(h + 1)`-digest
      relaxed-ECDSA counts (`arrNum`, `tag113_forgery_*`, `tag224_forgery_*`, `tag424_forgery_*`)
      live in the companion workspace `pqsb-lean`.
    - *PQSB-legacy subset-hash independence & hash-chain homogeneity:* `LegacyParams` models
      independent per-slot subset-hash oracles `(i, S) ↦ C` (matching distinct-subset-size rows
      such as `(3,4,5)`, whereas equal-subset-size `(4,4,4)` shared-subset-digest correlation `Γ`
      is bounded in `pqsb-lean/PQSB/PaperBounds.lean`), and models all `d + 1` chain links with
      a homogeneous level-separated random oracle `In X V d → V` (abstracting away heterogeneous
      `SHA1`/`SHA256` output lengths and cross-hash `SHA1(Σ_i) = C_e` collisions).
    - *Open security & interpreter boundaries:* all theorems are classical finite-domain
      probability inequalities in the random-oracle model (`ℝ≥0∞`); computational hardness,
      **quantum/QROM security**, and **Bitcoin Core consensus Script interpreter equivalence**
      remain explicitly open. -/
namespace Introspection.Script.PQSBInstantiation
open OracleComp OracleSpec Malleable Malleable.CommitReveal Malleable.HashChain Introspection.Script
open scoped ENNReal

/-! ## 1. Bucketed disjoint secret generation (§5.2.1) -/

section BucketSecrets
variable {N : ℕ} {B X : Type}

/-- Draw `N` independent secrets, one uniformly from each entry's bucket `bucket e`. -/
noncomputable def bucketSecrets [Fintype B] [SampleableType B] (bucket : Fin N → B → X) :
    ProbComp (Fin N → X) :=
  (fun (f : Fin N → B) (e : Fin N) => bucket e (f e)) <$> ($ᵗ (Fin N → B))

/-- Predicate asserting that every entry `e` draws its secret from `bucket e`. -/
def InBuckets (bucket : Fin N → B → X) (x : Fin N → X) : Prop :=
  ∀ e : Fin N, ∃ b : B, x e = bucket e b

theorem bucketSecrets_inBuckets [Fintype B] [SampleableType B] (bucket : Fin N → B → X) :
    ∀ x ∈ support (bucketSecrets bucket), InBuckets bucket x := by
  intro x hx e
  simp only [bucketSecrets, support_map, Set.mem_image] at hx
  obtain ⟨f, -, rfl⟩ := hx
  exact ⟨f e, rfl⟩

theorem bucketSecrets_injective [Fintype B] [SampleableType B] (bucket : Fin N → B → X)
    (hdisj : ∀ e₁ b₁ e₂ b₂, bucket e₁ b₁ = bucket e₂ b₂ → e₁ = e₂ ∧ b₁ = b₂) :
    ∀ x ∈ support (bucketSecrets bucket), Function.Injective x := by
  intro x hx
  simp only [bucketSecrets, support_map, Set.mem_image] at hx
  obtain ⟨f, -, rfl⟩ := hx
  intro e₁ e₂ heq
  exact (hdisj e₁ (f e₁) e₂ (f e₂) heq).1

theorem bucketSecrets_guessBound [Fintype B] [DecidableEq B] [SampleableType B] [Nonempty B]
    [Fintype X] (bucket : Fin N → B → X)
    (hdisj : ∀ e₁ b₁ e₂ b₂, bucket e₁ b₁ = bucket e₂ b₂ → e₁ = e₂ ∧ b₁ = b₂) :
    GuessBound (bucketSecrets bucket) (Fintype.card B : ℝ≥0∞)⁻¹ := by
  classical
  let lift : (Fin N → B) → (Fin N → X) := fun f e => bucket e (f e)
  have hlift_inj : Function.Injective lift := by
    intro f₁ f₂ h
    funext e
    exact (hdisj e (f₁ e) e (f₂ e) (congrFun h e)).2
  intro e y
  simp only [bucketSecrets, prEvent_map]
  by_cases hy : ∃ g₀ : Fin N → B, lift g₀ = y
  · obtain ⟨g₀, rfl⟩ := hy
    have h1 : Pr{let g ← $ᵗ (Fin N → B)}[lift g = lift g₀] =
        Pr{let g ← $ᵗ (Fin N → B)}[g = g₀] :=
      prEvent_congr _ _ _ fun g => hlift_inj.eq_iff
    have h2 : Pr{let g ← $ᵗ (Fin N → B)}[∀ e', e' ≠ e → lift g e' = lift g₀ e'] =
        Pr{let g ← $ᵗ (Fin N → B)}[∀ e', e' ≠ e → g e' = g₀ e'] := by
      refine prEvent_congr _ _ _ fun g => forall₂_congr fun e' _ => ?_
      exact ⟨fun h => (hdisj e' (g e') e' (g₀ e') h).2, fun h => congrArg (bucket e') h⟩
    have h3 : Pr{let g ← $ᵗ (Fin N → B)}[∀ e', e' ≠ e → g e' = g₀ e'] =
        (Fintype.card B : ℝ≥0∞) * Pr{let g ← $ᵗ (Fin N → B)}[g = g₀] := by
      have heq : Pr{let g ← $ᵗ (Fin N → B)}[∀ e', e' ≠ e → g e' = g₀ e'] =
          Pr{let g ← $ᵗ (Fin N → B)}[∃ b ∈ (Finset.univ : Finset B), g = Function.update g₀ e b] := by
        refine prEvent_congr _ _ _ fun g => ?_
        constructor
        · intro h
          refine ⟨g e, Finset.mem_univ _, ?_⟩
          funext e'
          by_cases he : e' = e
          · subst he; simp
          · simp [he, h e' he]
        · rintro ⟨b, -, rfl⟩ e' he'
          simp [he']
      rw [heq, prEvent_exists_finset_eq_sum (Finset.univ : Finset B) ($ᵗ (Fin N → B))
        (fun b g => g = Function.update g₀ e b) (fun g a _ b _ ha hb => by
          have := ha.symm.trans hb
          have hval := congrFun this e
          simpa using hval)]
      have hterm : ∀ b : B, Pr{let g ← $ᵗ (Fin N → B)}[g = Function.update g₀ e b] =
          Pr{let g ← $ᵗ (Fin N → B)}[g = g₀] := fun b => by
        rw [SampleableType.prEvent_uniformSample_eq_singleton,
            SampleableType.prEvent_uniformSample_eq_singleton]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h1, h2, h3, ← mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
      one_mul]
  · have hzero : Pr{let g ← $ᵗ (Fin N → B)}[lift g = y] = 0 :=
      prEvent_eq_zero_of_forall_not _ _ fun g hg => hy ⟨g, hg⟩
    rw [hzero]
    exact zero_le

end BucketSecrets

/-! ## 2. HashChain forward-derivation soundness & sequential/split `SimTree` builders -/

section HashChainHelpers

/-- Extract the root secret from a depth-`0` `HashChain` opening `Val X V`. -/
def revealedSecret {X V : Type} : Val X V → Option X
  | .inl x => some x
  | .inr _ => none

theorem revealedSecret_honestVal_zero {X V : Type} {N d : ℕ} (H : In X V d → V) (x : Fin N → X)
    (e : Fin N) :
    revealedSecret (honestVal H x e ⟨0, Nat.zero_lt_succ d⟩) = some (x e) := rfl

/-- When the public commitments `commit H x : Fin N → V` are injective and every component
    `j` of `g₀ = (n₀, s₀)` carries its honest hash-chain opening, any variant `(n, s)` in
    `(HashChain.scheme ...).mall H (commit H x) (full g₀)` satisfies:
    1. `adm n = true`,
    2. every opening `s i` equals `honestVal H x (n i).1 (n i).2` (in particular, at depth `0`,
       `s i = Sum.inl (x (n i).1)`), and
    3. every entry `(n i).1` at depth `(n i).2` was opened by `g₀` at some depth `(n₀ j).2 ≤ (n i).2`. -/
theorem hashChain_mall_entry_le {X V : Type} {N d t : ℕ} [DecidableEq V]
    (secrets : ProbComp (Fin N → X))
    (allowed : (Fin t → Option (Sel N d)) → Fin t → Sel N d → Bool)
    (adm : (Fin t → Sel N d) → Bool) (ht : 0 < t)
    (H : In X V d → V) (x : Fin N → X) (hinj : Function.Injective (commit H x))
    (n₀ : Fin t → Sel N d) (s₀ : Fin t → Val X V)
    (hs₀ : ∀ j, s₀ j = honestVal H x (n₀ j).1 (n₀ j).2)
    (n : Fin t → Sel N d) (s : Fin t → Val X V)
    (hmall : (n, s) ∈ (HashChain.scheme secrets allowed adm ht).mall H (commit H x)
      (fun j => some (n₀ j, s₀ j))) :
    adm n = true ∧
      ∀ i : Fin t, s i = honestVal H x (n i).1 (n i).2 ∧
        ∃ j : Fin t, (n i).1 = (n₀ j).1 ∧ (n₀ j).2 ≤ (n i).2 := by
  have hmem := (HashChain.mem_mall_iff secrets allowed adm ht H (commit H x)
    (fun j => some (n₀ j, s₀ j)) n s).mp hmall
  have hver := (HashChain.verify_iff secrets allowed adm ht H (commit H x) n s).mp hmem.1
  refine ⟨hver.1, fun i => ?_⟩
  obtain ⟨j, m, v, hj, q', q, hle, hq', hq, hwalk⟩ := hmem.2 i
  have hmv : m = n₀ j ∧ v = s₀ j := Prod.mk.inj (Option.some.inj hj.symm)
  rcases hmv with ⟨rfl, rfl⟩
  rw [hs₀ j] at hq'
  have hq'_eq : q' = honestIn H x (n₀ j).1 (n₀ j).2 :=
    Option.some.inj (hq'.symm.trans (toIn_honestVal H x (n₀ j).1 (n₀ j).2))
  subst hq'_eq
  have hrle : (n₀ j).2 ≤ (n i).2 := by
    rwa [honestIn_level] at hle
  have hq_eq : q = honestIn H x (n₀ j).1 (n i).2 := by
    rw [← hwalk]
    exact walkIn_honestIn H x (n₀ j).1 (n₀ j).2 (n i).2 hrle
  have hchk := hver.2 i
  unfold checkOpening at hchk
  rw [hq] at hchk
  have heval : evalIn H q = commit H x (n i).1 := of_decide_eq_true hchk
  rw [hq_eq, evalIn_honestIn] at heval
  have he_eq : (n i).1 = (n₀ j).1 := (hinj heval).symm
  have hs_eq : s i = honestVal H x (n i).1 (n i).2 := by
    have hval := (Val.toIn_eq_some_iff.mp hq).2
    rw [← hval, hq_eq, ← he_eq]
    rfl
  exact ⟨hs_eq, j, he_eq, hrle⟩

/-- Request a contiguous range `[offset, offset + len)` of components sequentially (with `0`
    queries to `H`) and pass the collected `Fin len → S` answers to continuation `cont`. -/
def requestRangeAux {X V N S α : Type} {t : ℕ} (offset len : ℕ) (hlen : offset + len ≤ t)
    (sel : Fin len → N) (cont : (Fin len → S) → SimTree X V N S t α) :
    (m : ℕ) → (m ≤ len) → (Fin m → S) → SimTree X V N S t α
  | m, hm, acc =>
    if hlt : m < len then
      .request ⟨offset + m, by omega⟩ (sel ⟨m, hlt⟩) fun s =>
        requestRangeAux offset len hlen sel cont (m + 1) hlt (Fin.snoc (α := fun _ => S) acc s)
    else
      have heq : m = len := Nat.le_antisymm hm (Nat.not_lt.mp hlt)
      cont (heq ▸ acc)
termination_by m => len - m

def requestRange {X V N S α : Type} {t : ℕ} (offset len : ℕ) (hlen : offset + len ≤ t)
    (sel : Fin len → N) (cont : (Fin len → S) → SimTree X V N S t α) : SimTree X V N S t α :=
  requestRangeAux offset len hlen sel cont 0 (Nat.zero_le len) Fin.elim0

theorem requestRangeAux_within {X V N S α : Type} {t : ℕ} (offset len : ℕ) (hlen : offset + len ≤ t)
    (sel : Fin len → N) (cont : (Fin len → S) → SimTree X V N S t α)
    (hcont : ∀ s, (cont s).Within 0) :
    ∀ (m : ℕ) (hm : m ≤ len) (acc : Fin m → S),
      (requestRangeAux offset len hlen sel cont m hm acc).Within 0 := by
  intro m hm acc
  unfold requestRangeAux
  split_ifs with hlt
  · exact SimTree.Within.request _ _ _ _ fun s =>
      requestRangeAux_within offset len hlen sel cont hcont (m + 1) hlt _
  · exact hcont _
termination_by m => len - m

theorem requestRange_within {X V N S α : Type} {t : ℕ} (offset len : ℕ) (hlen : offset + len ≤ t)
    (sel : Fin len → N) (cont : (Fin len → S) → SimTree X V N S t α)
    (hcont : ∀ s, (cont s).Within 0) :
    (requestRange offset len hlen sel cont).Within 0 :=
  requestRangeAux_within offset len hlen sel cont hcont 0 (Nat.zero_le len) Fin.elim0

theorem requestRangeAux_run {X V K P N S α : Type} {t : ℕ}
    (sch : Malleable.Scheme X V K P N S t) (hallow : ∀ τ i n, sch.allowed τ i n = true)
    (H : X → V) (key : K) (offset len : ℕ) (hlen : offset + len ≤ t)
    (sel : Fin len → N) (cont : (Fin len → S) → SimTree X V N S t α) :
    ∀ (m : ℕ) (hm : m ≤ len) (acc : Fin m → S) (τ₀ τ : Requests N S t),
      (∀ i : Fin m, acc i = sch.sign H key ⟨offset + i.val, by omega⟩
        (sel ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)) →
      (∀ i : Fin t, i.val < offset → τ i = τ₀ i) →
      (∀ i : Fin t, ∀ (h1 : offset ≤ i.val) (h2 : i.val < offset + m),
        τ i = some (sel ⟨i.val - offset, by omega⟩, sch.sign H key i (sel ⟨i.val - offset, by omega⟩))) →
      (∀ i : Fin t, offset + m ≤ i.val → i.val < offset + len → τ i = none) →
      (∀ i : Fin t, offset + len ≤ i.val → τ i = τ₀ i) →
      (requestRangeAux offset len hlen sel cont m hm acc).run sch H key τ =
        (cont (fun j => sch.sign H key ⟨offset + j.val, by omega⟩ (sel j))).run sch H key
          (fun i =>
            if h : offset ≤ i.val ∧ i.val < offset + len then
              some (sel ⟨i.val - offset, by omega⟩, sch.sign H key i (sel ⟨i.val - offset, by omega⟩))
            else τ₀ i) := by
  intro m hm acc τ₀ τ hacc hlt_off hin hnone hge_end
  unfold requestRangeAux
  split_ifs with hlt
  · simp only [SimTree.run]
    have hnone_m : τ ⟨offset + m, by omega⟩ = none := hnone ⟨offset + m, by omega⟩ le_rfl (by dsimp; omega)
    simp only [hnone_m, Option.isNone_none, hallow, Bool.and_self, ↓reduceIte]
    refine requestRangeAux_run sch hallow H key offset len hlen sel cont (m + 1) hlt
      (Fin.snoc (α := fun _ => S) acc (sch.sign H key ⟨offset + m, by omega⟩ (sel ⟨m, hlt⟩)))
      τ₀
      (Function.update τ ⟨offset + m, by omega⟩
        (some (sel ⟨m, hlt⟩, sch.sign H key ⟨offset + m, by omega⟩ (sel ⟨m, hlt⟩))))
      ?_ ?_ ?_ ?_ ?_
    · intro i
      cases i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last (α := fun _ => S)]; rfl
      | cast j =>
        rw [Fin.snoc_castSucc (α := fun _ => S)]; exact hacc j
    · intro i hi
      rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]
      exact hlt_off i hi
    · intro i h1 h2
      by_cases him : i.val = offset + m
      · cases i with
        | mk iv hiv =>
          simp only at him
          subst him
          simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq]
          have hsub : offset + m - offset = m := by omega
          exact ⟨congrArg sel (Fin.ext hsub.symm),
            congrArg (sch.sign H key ⟨offset + m, hiv⟩) (congrArg sel (Fin.ext hsub.symm))⟩
      · rw [Function.update_of_ne (fun h => him (congrArg Fin.val h))]
        exact hin i h1 (by omega)
    · intro i h1 h2
      rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]
      exact hnone i (by omega) h2
    · intro i hi
      rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]
      exact hge_end i hi
  · have heq : m = len := Nat.le_antisymm hm (Nat.not_lt.mp hlt)
    subst heq
    have hacc_eq : acc = fun j => sch.sign H key ⟨offset + j.val, by omega⟩ (sel j) :=
      funext hacc
    have hτ_eq : τ = fun i =>
        if h : offset ≤ i.val ∧ i.val < offset + m then
          some (sel ⟨i.val - offset, by omega⟩, sch.sign H key i (sel ⟨i.val - offset, by omega⟩))
        else τ₀ i := by
      funext i
      split_ifs with h
      · exact hin i h.1 h.2
      · by_cases hlt' : i.val < offset
        · exact hlt_off i hlt'
        · exact hge_end i (by omega)
    rw [hacc_eq, hτ_eq]
termination_by m => len - m

/-- Request all `t` components `0, …, t - 1` sequentially with `0` queries to `H`. -/
def requestAll {X V N S α : Type} {t : ℕ} (sel : Fin t → N) (k : (Fin t → S) → α) :
    SimTree X V N S t α :=
  requestRange 0 t (by omega) sel fun s => .done (k s)

theorem requestAll_within {X V N S α : Type} {t : ℕ} (sel : Fin t → N) (k : (Fin t → S) → α) :
    (@requestAll X V N S α t sel k).Within 0 :=
  requestRange_within 0 t (by omega) sel _ fun _ => .done _ _

theorem requestAll_run {X V K P N S α : Type} {t : ℕ}
    (sch : Malleable.Scheme X V K P N S t) (hallow : ∀ τ i n, sch.allowed τ i n = true)
    (H : X → V) (key : K) (sel : Fin t → N) (k : (Fin t → S) → α) :
    (requestAll sel k).run sch H key Requests.empty =
      some (k (fun i => sch.sign H key i (sel i)),
        fun i => some (sel i, sch.sign H key i (sel i))) := by
  unfold requestAll requestRange
  rw [requestRangeAux_run sch hallow H key 0 t (by omega) sel (fun s => .done (k s)) 0
    (Nat.zero_le t) Fin.elim0 Requests.empty Requests.empty
    (fun i => Fin.elim0 i) (fun _ h => by omega) (fun _ _ h => by omega)
    (fun _ _ _ => rfl) (fun _ _ => rfl)]
  simp only [SimTree.run, Option.some.injEq, Prod.mk.injEq]
  constructor
  · congr 1
    funext i
    have hfi : (⟨0 + i.val, by omega⟩ : Fin t) = i := Fin.ext (Nat.zero_add i.val)
    rw [hfi]
  · funext i
    have hi : 0 ≤ i.val ∧ i.val < 0 + t := ⟨Nat.zero_le _, by omega⟩
    simp only [hi, and_self, ↓reduceDIte]
    have hfi : (⟨i.val - 0, by omega⟩ : Fin t) = i := Fin.ext (Nat.sub_zero i.val)
    rw [hfi]

/-- Two-phase adaptive request tree for `Fin (k + r)`: requests components `0, …, k - 1`
    with `sel1`, inspects the returned answers `s1 : Fin k → S` to choose `sel2 s1`, then
    requests components `k, …, k + r - 1` with `sel2 s1`, making `0` queries to `H`. -/
def requestSplit {X V N S α : Type} {k r : ℕ} (sel1 : Fin k → N)
    (sel2 : (Fin k → S) → (Fin r → N)) (out : (Fin k → S) → (Fin r → S) → α) :
    SimTree X V N S (k + r) α :=
  requestRange 0 k (by omega) sel1 fun s1 =>
    requestRange k r (by omega) (sel2 s1) fun s2 => .done (out s1 s2)

theorem requestSplit_within {X V N S α : Type} {k r : ℕ} (sel1 : Fin k → N)
    (sel2 : (Fin k → S) → (Fin r → N)) (out : (Fin k → S) → (Fin r → S) → α) :
    (@requestSplit X V N S α k r sel1 sel2 out).Within 0 :=
  requestRange_within 0 k (by omega) sel1 _ fun _ =>
    requestRange_within k r (by omega) _ _ fun _ => .done _ _

theorem requestSplit_run {X V K P N S α : Type} {k r : ℕ}
    (sch : Malleable.Scheme X V K P N S (k + r)) (hallow : ∀ τ i n, sch.allowed τ i n = true)
    (H : X → V) (key : K) (sel1 : Fin k → N) (sel2 : (Fin k → S) → (Fin r → N))
    (out : (Fin k → S) → (Fin r → S) → α) :
    let s1 : Fin k → S := fun i => sch.sign H key (Fin.castAdd r i) (sel1 i)
    let s2 : Fin r → S := fun j => sch.sign H key (Fin.natAdd k j) (sel2 s1 j)
    let sel : Fin (k + r) → N := Fin.addCases sel1 (sel2 s1)
    (requestSplit sel1 sel2 out).run sch H key Requests.empty =
      some (out s1 s2, fun i => some (sel i, sch.sign H key i (sel i))) := by
  intro s1 s2 sel
  unfold requestSplit requestRange
  rw [requestRangeAux_run sch hallow H key 0 k (by omega) sel1 _ 0 (Nat.zero_le k) Fin.elim0
    Requests.empty Requests.empty
    (fun i => Fin.elim0 i) (fun _ h => by omega) (fun _ _ h => by omega)
    (fun _ _ _ => rfl) (fun _ _ => rfl)]
  have hs1 : (fun j : Fin k => sch.sign H key ⟨0 + j.val, by omega⟩ (sel1 j)) = s1 := by
    funext j
    have hfi : (⟨0 + j.val, by omega⟩ : Fin (k + r)) = Fin.castAdd r j := Fin.ext (Nat.zero_add j.val)
    rw [hfi]
  rw [hs1]
  set τ1 : Requests N S (k + r) := fun i =>
    if h : 0 ≤ i.val ∧ i.val < 0 + k then
      some (sel1 ⟨i.val - 0, by omega⟩, sch.sign H key i (sel1 ⟨i.val - 0, by omega⟩))
    else Requests.empty i
  rw [requestRangeAux_run sch hallow H key k r (by omega) (sel2 s1) _ 0 (Nat.zero_le r) Fin.elim0
    τ1 τ1
    (fun i => Fin.elim0 i) (fun _ _ => rfl) (fun _ _ h => by omega)
    (fun i h1 _ => by simp only [τ1, show ¬ (0 ≤ i.val ∧ i.val < 0 + k) by omega, ↓reduceDIte]; rfl)
    (fun _ _ => rfl)]
  simp only [SimTree.run, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rfl
  · funext i
    cases i using Fin.addCases with
    | left j =>
      have h1 : ¬ (k ≤ (Fin.castAdd r j).val ∧ (Fin.castAdd r j).val < k + r) := by simp
      have h2 : 0 ≤ (Fin.castAdd r j).val ∧ (Fin.castAdd r j).val < 0 + k := by simp
      simp only [h1, ↓reduceDIte, τ1, h2, and_self, sel, Fin.addCases_left]
      have hsub : (⟨(Fin.castAdd r j).val - 0, by omega⟩ : Fin k) = j := Fin.ext (by simp)
      rw [hsub]
    | right j =>
      have h1 : k ≤ (Fin.natAdd k j).val ∧ (Fin.natAdd k j).val < k + r := by simp
      simp only [h1, and_self, ↓reduceDIte, sel, Fin.addCases_right]
      have hsub : (⟨(Fin.natAdd k j).val - k, by omega⟩ : Fin r) = j := Fin.ext (by simp)
      rw [hsub]

/-- Helper: uniform sample probability of an event on a `Fintype` equals card / total card. -/
theorem prEvent_uniformSample_eq_card_div {α : Type} [Fintype α] [SampleableType α]
    (P : α → Prop) [DecidablePred P] :
    Pr{let x ← $ᵗ α}[P x] = ((Finset.univ.filter P).card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
  have heq : Pr{let x ← $ᵗ α}[P x] =
      Pr{let x ← $ᵗ α}[∃ a ∈ Finset.univ.filter P, x = a] :=
    prEvent_congr _ _ _ fun x => by simp
  rw [heq, prEvent_exists_finset_eq_sum (Finset.univ.filter P) ($ᵗ α) (fun a x => x = a)
    (fun x a _ b _ ha hb => ha.symm.trans hb)]
  simp_rw [SampleableType.prEvent_uniformSample_eq_singleton]
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end HashChainHelpers

/-! ## 3. Lifting from duplicate-commitment-checked verification to unrestricted verification -/

section CollisionLift
variable {X V M R W G : Type} {N d t : ℕ}
variable [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [SampleableType V]
variable [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R] [SampleableType W] [SampleableType R]

/-- If `c_raw` and `c_inj` share the same `HashChain.scheme` base, `search`, and `baseOf`, and
    their `check` predicates agree whenever the public commitment vector `p : Fin N → V` is
    injective, then `c_raw.advantage T adv` exceeds `c_inj.advantage T adv` by at most the
    keygen chain-collision bound `(d + 1) · (N choose 2) / |V|`. -/
theorem advantage_raw_le_inj_add_collision
    (secrets : ProbComp (Fin N → X))
    (hinj : ∀ x ∈ support secrets, Function.Injective x)
    (allowed : (Fin t → Option (Sel N d)) → Fin t → Sel N d → Bool)
    (adm : (Fin t → Sel N d) → Bool) (ht : 0 < t)
    (c_raw c_inj : Construction (In X V d) V ((Fin N → X) × (Fin N → V)) (Fin N → V)
      (Sel N d) (Val X V) t W G)
    (hbase_raw : c_raw.base = HashChain.scheme secrets allowed adm ht)
    (hbase_inj : c_inj.base = HashChain.scheme secrets allowed adm ht)
    (hsearch : c_raw.search = c_inj.search)
    (hbaseOf : c_raw.baseOf = c_inj.baseOf)
    (hcheck : ∀ p w g, Function.Injective p → c_raw.check p w g = c_inj.check p w g)
    (T : ℕ) (adv : Introspection.Script.Adversary (In X V d) V (Fin N → V) M R W G) :
    c_raw.advantage T adv ≤
      c_inj.advantage T adv +
        ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  have hagree : ∀ H (chal : M × R → W) (k : (Fin N → X) × (Fin N → V)) (ρs : Fin T → R)
      (a : Tree (In X V d) V M R W G),
      Function.Injective k.2 →
      c_raw.wins H chal k ρs a → c_inj.wins H chal k ρs a := by
    intro H chal k ρs a hpk hw
    have hver : ∀ m ρ g, c_raw.verify H chal k.2 m ρ g = c_inj.verify H chal k.2 m ρ g := by
      intro m ρ g
      unfold Construction.verify
      rw [hbase_raw, hbase_inj, hbaseOf, hcheck k.2 (chal (m, ρ)) g hpk]
    have hsign : ∀ m, c_raw.sign H chal k m ρs = c_inj.sign H chal k m ρs := by
      intro m
      have hr : ∀ l : List (R × W), c_raw.rounds H k l = c_inj.rounds H k l := by
        intro l
        induction l with
        | nil => rfl
        | cons hd tl ih =>
          simp only [Construction.rounds, hsearch]
          cases c_inj.search H k hd.2 <;> simp [ih]
      unfold Construction.sign
      rw [hr]
    unfold Construction.wins at hw ⊢
    cases ha : a.run H chal with
    | output m ρ g =>
      simp only [ha, hbase_raw, hbase_inj, HashChain.pk_eq] at hw ⊢
      rwa [← hver]
    | request m next =>
      simp only [ha, hbase_raw, hbase_inj, HashChain.pk_eq, hsign] at hw ⊢
      exact ⟨hw.1, by rw [← hver]; exact hw.2⟩
  have hcoll : Pr{let w ← c_raw.experiment T adv}[¬ Function.Injective w.2.2.1.2] ≤
      ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
    simp only [Construction.experiment, hbase_raw, HashChain.keygen_eq, prEvent_norm]
    rw [prEvent_bind_bind_swap]
    refine prEvent_bind_le _ _ fun chal _ => ?_
    rw [prEvent_bind_bind_swap]
    refine prEvent_bind_le _ _ fun x hx => ?_
    refine le_trans ?_ (HashChain.not_chainDistinct_le x (hinj x hx))
    have hr : (fun H : In X V d → V => ¬ ChainDistinct H x) <$> ($ᵗ (In X V d → V)) =
        ($ᵗ (In X V d → V)) >>= fun H => pure (¬ ChainDistinct H x) := (bind_pure_comp _ _).symm
    rw [hr]
    refine prEvent_bind_mono _ _ _ fun H _ => ?_
    by_cases hd : ChainDistinct H x
    · have hpkinj : Function.Injective (commit H x) := hd ⟨d, Nat.lt_succ_self d⟩
      refine le_trans ?_ zero_le
      exact prEvent_bind_le' _ _ 0 fun _ _ =>
        le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun _ => not_not.mpr hpkinj)
    · simp only [hd, not_false_eq_true, prEvent_pure_prop, ↓reduceIte]
      exact prEvent_le_one _
  have hexp : c_raw.experiment T adv = c_inj.experiment T adv := by
    unfold Construction.experiment
    rw [hbase_raw, hbase_inj]
  calc c_raw.advantage T adv
      ≤ Pr{let w ← c_raw.experiment T adv}[
          c_inj.wins w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 ∨ ¬ Function.Injective w.2.2.1.2] := by
        refine prEvent_mono _ _ _ fun w hw => ?_
        by_cases hp : Function.Injective w.2.2.1.2
        · exact Or.inl (hagree w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 hp hw)
        · exact Or.inr hp
    _ ≤ Pr{let w ← c_raw.experiment T adv}[c_inj.wins w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2] +
          Pr{let w ← c_raw.experiment T adv}[¬ Function.Injective w.2.2.1.2] :=
        prEvent_or_le _ _ _
    _ ≤ Pr{let w ← c_raw.experiment T adv}[c_inj.wins w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2] +
          ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ :=
        add_le_add le_rfl hcoll
    _ = c_inj.advantage T adv +
          ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
        rw [hexp]; rfl

/-- Unbounded `T → ∞` version of `advantage_raw_le_inj_add_collision`. -/
theorem unboundedAdvantage_raw_le_inj_add_collision
    (secrets : ProbComp (Fin N → X))
    (hinj : ∀ x ∈ support secrets, Function.Injective x)
    (allowed : (Fin t → Option (Sel N d)) → Fin t → Sel N d → Bool)
    (adm : (Fin t → Sel N d) → Bool) (ht : 0 < t)
    (c_raw c_inj : Construction (In X V d) V ((Fin N → X) × (Fin N → V)) (Fin N → V)
      (Sel N d) (Val X V) t W G)
    (hbase_raw : c_raw.base = HashChain.scheme secrets allowed adm ht)
    (hbase_inj : c_inj.base = HashChain.scheme secrets allowed adm ht)
    (hsearch : c_raw.search = c_inj.search)
    (hbaseOf : c_raw.baseOf = c_inj.baseOf)
    (hcheck : ∀ p w g, Function.Injective p → c_raw.check p w g = c_inj.check p w g)
    (adv : Introspection.Script.Adversary (In X V d) V (Fin N → V) M R W G) :
    c_raw.unboundedAdvantage adv ≤
      c_inj.unboundedAdvantage adv +
        ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  refine iSup_le fun T => ?_
  have hagree : ∀ H (chal : M × R → W) (k : (Fin N → X) × (Fin N → V)) (ρs : Fin T → R)
      (a : Tree (In X V d) V M R W G),
      Function.Injective k.2 →
      c_raw.winsWithin H chal k ρs a → c_inj.winsWithin H chal k ρs a := by
    intro H chal k ρs a hpk hw
    have hver : ∀ m ρ g, c_raw.verify H chal k.2 m ρ g = c_inj.verify H chal k.2 m ρ g := by
      intro m ρ g
      unfold Construction.verify
      rw [hbase_raw, hbase_inj, hbaseOf, hcheck k.2 (chal (m, ρ)) g hpk]
    have hsign : ∀ m, c_raw.sign H chal k m ρs = c_inj.sign H chal k m ρs := by
      intro m
      have hr : ∀ l : List (R × W), c_raw.rounds H k l = c_inj.rounds H k l := by
        intro l
        induction l with
        | nil => rfl
        | cons hd tl ih =>
          simp only [Construction.rounds, hsearch]
          cases c_inj.search H k hd.2 <;> simp [ih]
      unfold Construction.sign
      rw [hr]
    unfold Construction.winsWithin at hw ⊢
    cases ha : a.run H chal with
    | output m ρ g =>
      simp only [ha, hbase_raw, hbase_inj, HashChain.pk_eq] at hw ⊢
      rwa [← hver]
    | request m next =>
      simp only [ha, hbase_raw, hbase_inj, HashChain.pk_eq, hsign] at hw ⊢
      exact ⟨hw.1, hw.2.1, by rw [← hver]; exact hw.2.2⟩
  have hcoll : Pr{let w ← c_raw.experiment T adv}[¬ Function.Injective w.2.2.1.2] ≤
      ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
    simp only [Construction.experiment, hbase_raw, HashChain.keygen_eq, prEvent_norm]
    rw [prEvent_bind_bind_swap]
    refine prEvent_bind_le _ _ fun chal _ => ?_
    rw [prEvent_bind_bind_swap]
    refine prEvent_bind_le _ _ fun x hx => ?_
    refine le_trans ?_ (HashChain.not_chainDistinct_le x (hinj x hx))
    have hr : (fun H : In X V d → V => ¬ ChainDistinct H x) <$> ($ᵗ (In X V d → V)) =
        ($ᵗ (In X V d → V)) >>= fun H => pure (¬ ChainDistinct H x) := (bind_pure_comp _ _).symm
    rw [hr]
    refine prEvent_bind_mono _ _ _ fun H _ => ?_
    by_cases hd : ChainDistinct H x
    · have hpkinj : Function.Injective (commit H x) := hd ⟨d, Nat.lt_succ_self d⟩
      refine le_trans ?_ zero_le
      exact prEvent_bind_le' _ _ 0 fun _ _ =>
        le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun _ => not_not.mpr hpkinj)
    · simp only [hd, not_false_eq_true, prEvent_pure_prop, ↓reduceIte]
      exact prEvent_le_one _
  have hexp : c_raw.experiment T adv = c_inj.experiment T adv := by
    unfold Construction.experiment
    rw [hbase_raw, hbase_inj]
  calc c_raw.advantageWithin T adv
      ≤ Pr{let w ← c_raw.experiment T adv}[
          c_inj.winsWithin w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 ∨ ¬ Function.Injective w.2.2.1.2] := by
        refine prEvent_mono _ _ _ fun w hw => ?_
        by_cases hp : Function.Injective w.2.2.1.2
        · exact Or.inl (hagree w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 hp hw)
        · exact Or.inr hp
    _ ≤ Pr{let w ← c_raw.experiment T adv}[c_inj.winsWithin w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2] +
          Pr{let w ← c_raw.experiment T adv}[¬ Function.Injective w.2.2.1.2] :=
        prEvent_or_le _ _ _
    _ ≤ Pr{let w ← c_raw.experiment T adv}[c_inj.winsWithin w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2] +
          ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ :=
        add_le_add le_rfl hcoll
    _ = c_inj.advantageWithin T adv +
          ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
        rw [hexp]; rfl
    _ ≤ c_inj.unboundedAdvantage adv +
          ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ :=
        add_le_add (le_iSup (fun n => c_inj.advantageWithin n adv) T) le_rfl

end CollisionLift

/-! ## 4. Concrete PQSB-SegWit Instantiation (`SimOne`, `d = 1`, `Γ = 1`) -/

section SegWit

/-- Parameters of a concrete PQSB-SegWit lock (`d = 1` two-link hash chains, `N` commitments,
    `h` signing positions opened at depth `0`, `c` pin tags opened at depth `1`, disjoint
    bucketed secrets of size `|B|`, secret-dependent equal-sized honest acceptance sets
    `A ℓ x` of card `a ℓ` that are disjoint across distinct buckets, secret-dependent relaxed
    verifier sets `A_adv ℓ x` of card `≤ a_adv ℓ`, public release rule `Rel`, pin-tag selector
    `tags`, and admissibility predicate `adm` capped at `μ` position arrangements per release).

    Models independent `Fin h → C` challenges (the ideal distance-predicate abstraction; chained
    `(h + 1)`-digest relaxed-ECDSA bounds are proved separately in `pqsb-lean`). -/
structure SegWitParams (N h c : ℕ) (X V B C : Type)
    [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [SampleableType V]
    [Fintype B] [DecidableEq B] [SampleableType B] [Nonempty B]
    [Fintype C] [DecidableEq C] [SampleableType C] where
  hh : 0 < h
  bucket : Fin N → B → X
  bucket_disj : ∀ e₁ b₁ e₂ b₂, bucket e₁ b₁ = bucket e₂ b₂ → e₁ = e₂ ∧ b₁ = b₂
  /-- Secret-dependent honest acceptance set `A ℓ x` for position `ℓ` and scalar `x : X`
      (representing `W_{L_ℓ} ± x`, of constant size `a ℓ = 4 L_ℓ`). -/
  A : Fin h → X → Finset C
  a : Fin h → ℕ
  a_pos : ∀ ℓ, 0 < a ℓ
  A_card : ∀ ℓ x, (A ℓ x).card = a ℓ
  /-- Bucketed separation: distinct commitment buckets have disjoint honest acceptance sets. -/
  A_disj : ∀ ℓ j₁ b₁ j₂ b₂, j₁ ≠ j₂ → Disjoint (A ℓ (bucket j₁ b₁)) (A ℓ (bucket j₂ b₂))
  /-- Secret-dependent relaxed verifier acceptance set `A_adv ℓ x` of card `≤ a_adv ℓ`. -/
  A_adv : Fin h → X → Finset C
  a_adv : Fin h → ℕ
  A_adv_card : ∀ ℓ x, (A_adv ℓ x).card ≤ a_adv ℓ
  Rel : Finset (Fin h → Fin N)
  Rel_nonempty : Rel.Nonempty
  tags : (Fin h → Fin N) → (Fin c → Fin N)
  adm : (Fin (h + c) → Sel N 1) → Bool
  μ : ℕ
  /-- Every admissible `h + c` selection tuple whose depth-0 entries lie in the released
      positions `j₀` and whose depth-1 entries lie in `j₀ ∪ tags j₀` yields at most `μ`
      distinct position-entry tuples `Fin h → Fin N`. -/
  arr_cap : ∀ j₀ ∈ Rel,
    (Finset.univ.filter fun es : Fin h → Fin N =>
      ∃ n : Fin (h + c) → Sel N 1,
        adm n = true ∧
        (∀ ℓ : Fin h, (n (Fin.castAdd c ℓ)).1 = es ℓ ∧ (n (Fin.castAdd c ℓ)).2 = ⟨0, by omega⟩) ∧
        (∀ ℓ : Fin h, ∃ ℓ' : Fin h, es ℓ = j₀ ℓ') ∧
        (∀ k : Fin c, (∃ ℓ' : Fin h, (n (Fin.natAdd h k)).1 = j₀ ℓ') ∨
          (∃ k' : Fin c, (n (Fin.natAdd h k)).1 = tags j₀ k'))).card ≤ μ
  adm_depths : ∀ n, adm n = true →
    (∀ ℓ : Fin h, (n (Fin.castAdd c ℓ)).2 = ⟨0, by omega⟩)

namespace SegWitParams
variable {N h c : ℕ} {X V B C : Type}
variable [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [SampleableType V]
variable [Fintype B] [DecidableEq B] [SampleableType B] [Nonempty B]
variable [Fintype C] [DecidableEq C] [SampleableType C]
variable (P : SegWitParams N h c X V B C)

/-- Combine `h` depth-0 position entries and `c` depth-1 pin-tag entries into a `Fin (h + c)`
    selection vector for `HashChain.scheme` (`d = 1`). -/
def combineSel (es : Fin h → Fin N) (ts : Fin c → Fin N) : Fin (h + c) → Sel N 1 :=
  Fin.addCases (fun ℓ => (es ℓ, ⟨0, by omega⟩)) (fun k => (ts k, ⟨1, by omega⟩))

theorem combineSel_castAdd (es : Fin h → Fin N) (ts : Fin c → Fin N) (ℓ : Fin h) :
    combineSel es ts (Fin.castAdd c ℓ) = (es ℓ, ⟨0, by omega⟩) := by
  simp [combineSel]

theorem combineSel_natAdd (es : Fin h → Fin N) (ts : Fin c → Fin N) (k : Fin c) :
    combineSel es ts (Fin.natAdd h k) = (ts k, ⟨1, by omega⟩) := by
  simp [combineSel]

/-- Inhabitant of `X` derived from `Rel_nonempty`, `hh`, and `[Nonempty B]`. -/
noncomputable def defaultX : X :=
  P.bucket (P.Rel_nonempty.choose ⟨0, P.hh⟩) (Classical.arbitrary B)

/-- Payload of a PQSB-SegWit signature: base selections and base openings (`baseOf = id`). -/
abbrev Payload (N h c : ℕ) (X V : Type) :=
  (Fin (h + c) → Sel N 1) × (Fin (h + c) → Val X V)

/-- Base malleable `HashChain.scheme` (`d = 1`) with bucketed disjoint secrets. -/
noncomputable def baseScheme :
    Malleable.Scheme (In X V 1) V ((Fin N → X) × (Fin N → V)) (Fin N → V)
      (Sel N 1) (Val X V) (h + c) :=
  HashChain.scheme (bucketSecrets P.bucket) (fun _ _ _ => true) P.adm (Nat.add_pos_left P.hh c)

/-- Honest `SimOne` search for a challenge tuple `w : Fin h → C` against secret scalars `k.1`. -/
noncomputable def segwitSearch (H : In X V 1 → V) (k : (Fin N → X) × (Fin N → V))
    (w : Fin h → C) : Option (Payload N h c X V) :=
  open Classical in
  if _hk : k.2 = commit H k.1 ∧ InBuckets P.bucket k.1 then
    if hc : ∃ j ∈ P.Rel, ∀ ℓ, w ℓ ∈ P.A ℓ (k.1 (j ℓ)) then
      let j := hc.choose
      let sel := combineSel j (P.tags j)
      some (sel, fun i => honestVal H k.1 (sel i).1 (sel i).2)
    else none
  else none

/-- Unrestricted puzzle check: extracts the revealed root secrets `x_ℓ` from the depth-`0`
    openings in `g.2` and verifies `w ℓ ∈ A_adv ℓ x_ℓ` at all `h` positions. -/
def checkRaw (_p : Fin N → V) (w : Fin h → C) (g : Payload N h c X V) : Bool :=
  decide (∀ ℓ : Fin h, ∃ x : X,
    revealedSecret (g.2 (Fin.castAdd c ℓ)) = some x ∧ w ℓ ∈ P.A_adv ℓ x)

/-- Duplicate-commitment-rejecting puzzle check (`Function.Injective p ∧ checkRaw`). -/
def checkInj (p : Fin N → V) (w : Fin h → C) (g : Payload N h c X V) : Bool :=
  decide (Function.Injective p) && P.checkRaw p w g

/-- Concrete PQSB-SegWit `Script.Construction` with duplicate-commitment check. -/
noncomputable def constructionInj :
    Construction (In X V 1) V ((Fin N → X) × (Fin N → V)) (Fin N → V)
      (Sel N 1) (Val X V) (h + c) (Fin h → C) (Payload N h c X V) where
  base := P.baseScheme
  search := P.segwitSearch
  baseOf := id
  check := P.checkInj
  search_sign := by
    intro H k w g hg
    unfold segwitSearch at hg
    split_ifs at hg with hk hc
    · cases Option.some.inj hg
      rfl

/-- Concrete PQSB-SegWit `Script.Construction` without duplicate-commitment check. -/
noncomputable def constructionRaw :
    Construction (In X V 1) V ((Fin N → X) × (Fin N → V)) (Fin N → V)
      (Sel N 1) (Val X V) (h + c) (Fin h → C) (Payload N h c X V) where
  base := P.baseScheme
  search := P.segwitSearch
  baseOf := id
  check := P.checkRaw
  search_sign := P.constructionInj.search_sign

/-- Completeness: whenever `A ℓ x ⊆ A_adv ℓ x` and `adm` accepts every release in `Rel`,
    every payload found by `segwitSearch` passes full `constructionRaw.verify`. -/
theorem honest_verifies {Msg Nonce : Type}
    (hsub : ∀ ℓ x, P.A ℓ x ⊆ P.A_adv ℓ x)
    (hadm : ∀ j ∈ P.Rel, P.adm (combineSel j (P.tags j)) = true)
    (H : In X V 1 → V) (chal : Msg × Nonce → Fin h → C) (k : (Fin N → X) × (Fin N → V))
    (m : Msg) (ρ : Nonce) (g : Payload N h c X V)
    (hg : P.segwitSearch H k (chal (m, ρ)) = some g) :
    P.constructionRaw.verify H chal (P.baseScheme.pk k) m ρ g = true := by
  classical
  unfold segwitSearch at hg
  split_ifs at hg with hk hc
  cases Option.some.inj hg
  unfold Construction.verify constructionRaw
  simp only [id_eq, Bool.and_eq_true]
  constructor
  · rw [baseScheme, HashChain.pk_eq, hk.1, HashChain.verify_iff]
    refine ⟨hadm hc.choose hc.choose_spec.1, fun i => ?_⟩
    unfold checkOpening
    rw [toIn_honestVal]
    simp only [evalIn_honestIn, decide_true]
  · unfold checkRaw
    simp only [decide_eq_true_eq]
    intro ℓ
    refine ⟨k.1 (hc.choose ℓ), ?_, hsub ℓ _ (hc.choose_spec.2 ℓ)⟩
    simp [combineSel_castAdd]; rfl

/-- Exact per-round success probability `θ = |Rel| · (∏ ℓ, a ℓ) / |C|^h`. -/
noncomputable def theta : ℝ≥0∞ :=
  ((P.Rel.card * ∏ ℓ : Fin h, P.a ℓ : ℕ) : ℝ≥0∞) / ((Fintype.card C : ℝ≥0∞) ^ h)

/-- Forger bound `α = μ · (∏ ℓ, a_adv ℓ) / |C|^h`. -/
noncomputable def alpha : ℝ≥0∞ :=
  ((P.μ * ∏ ℓ : Fin h, P.a_adv ℓ : ℕ) : ℝ≥0∞) / ((Fintype.card C : ℝ≥0∞) ^ h)

/-- Product of honest acceptance-set sizes `∏ ℓ, a ℓ`. -/
def prodA : ℕ := ∏ ℓ : Fin h, P.a ℓ

theorem prodA_pos : 0 < P.prodA :=
  Finset.prod_pos fun ℓ _ => P.a_pos ℓ

private noncomputable def piAEquiv (xs : Fin h → X) :
    {w : Fin h → C // w ∈ Fintype.piFinset fun ℓ => P.A ℓ (xs ℓ)} ≃ Fin P.prodA :=
  (Fintype.piFinset fun ℓ => P.A ℓ (xs ℓ)).equivFinOfCardEq (by
    rw [Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun ℓ _ => P.A_card ℓ (xs ℓ))

/-- Exact `SimOne` search simulator (`Qs = 0` queries to `H`, `Γ = 1`): draws `j ∈ Rel`
    uniformly, draws `u ← $ᵗ Fin (∏ ℓ, a ℓ)`, requests the `h + c` base components FIRST via
    `requestAll`, extracts the opened root secrets `xs ℓ` from `sigs`, and maps `u` into
    `∏ ℓ, A ℓ (xs ℓ)`. -/
noncomputable def simulator :
    Simulator (In X V 1) V (Fin N → V) (Sel N 1) (Val X V) (h + c)
      (Payload N h c X V) (Fin h → C) :=
  have : NeZero P.Rel.card := ⟨Nat.ne_of_gt P.Rel_nonempty.card_pos⟩
  have : NeZero P.prodA := ⟨Nat.ne_of_gt P.prodA_pos⟩
  fun _p => do
    let idx ← $ᵗ Fin P.Rel.card
    let u ← $ᵗ Fin P.prodA
    let j := (P.Rel.equivFin.symm idx).val
    let sel := combineSel j (P.tags j)
    return requestAll sel fun sigs =>
      let xs : Fin h → X := fun ℓ =>
        (revealedSecret (sigs (Fin.castAdd c ℓ))).getD P.defaultX
      let w : Fin h → C := ((P.piAEquiv xs).symm u).val
      ((sel, sigs), w)

theorem simulator_within_zero :
    ∀ p, ∀ s ∈ support (P.simulator p), s.Within 0 := by
  intro p s hs
  unfold simulator at hs
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hs
  obtain ⟨_, -, _, -, rfl⟩ := hs
  exact requestAll_within _ _

private theorem A_disj_of_inBuckets {x : Fin N → X} (hb : InBuckets P.bucket x)
    (ℓ : Fin h) {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂) :
    Disjoint (P.A ℓ (x j₁)) (P.A ℓ (x j₂)) := by
  obtain ⟨b₁, h₁⟩ := hb j₁
  obtain ⟨b₂, h₂⟩ := hb j₂
  rw [h₁, h₂]
  exact P.A_disj ℓ j₁ b₁ j₂ b₂ hne

private theorem successful_card {x : Fin N → X} (hb : InBuckets P.bucket x) :
    (Finset.univ.filter fun w : Fin h → C =>
      ∃ j ∈ P.Rel, ∀ ℓ, w ℓ ∈ P.A ℓ (x (j ℓ))).card = P.Rel.card * ∏ ℓ : Fin h, P.a ℓ := by
  have hset : (Finset.univ.filter fun w : Fin h → C => ∃ j ∈ P.Rel, ∀ ℓ, w ℓ ∈ P.A ℓ (x (j ℓ))) =
      P.Rel.biUnion fun j => Fintype.piFinset fun ℓ => P.A ℓ (x (j ℓ)) := by
    ext w
    simp [Fintype.mem_piFinset]
  rw [hset, Finset.card_biUnion]
  · simp only [Fintype.card_piFinset, P.A_card, Finset.sum_const, smul_eq_mul]
  · intro j _ j' _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw hw'
    rw [Fintype.mem_piFinset] at hw hw'
    apply hne
    funext ℓ
    by_contra hℓ
    exact Finset.disjoint_left.mp (P.A_disj_of_inBuckets hb ℓ hℓ) (hw ℓ) (hw' ℓ)

private theorem search_eq_some_iff {H : In X V 1 → V} {k : (Fin N → X) × (Fin N → V)}
    (hk : k.2 = commit H k.1) (hb : InBuckets P.bucket k.1)
    {w : Fin h → C} {g : Payload N h c X V} :
    P.segwitSearch H k w = some g ↔
      ∃ j ∈ P.Rel, (∀ ℓ, w ℓ ∈ P.A ℓ (k.1 (j ℓ))) ∧
        g = (combineSel j (P.tags j),
          fun i => honestVal H k.1 (combineSel j (P.tags j) i).1 (combineSel j (P.tags j) i).2) := by
  unfold segwitSearch
  simp only [hk, hb, and_self, ↓reduceDIte]
  split_ifs with hc
  · have hspec := hc.choose_spec
    constructor
    · intro hg
      cases Option.some.inj hg
      exact ⟨hc.choose, hspec.1, hspec.2, rfl⟩
    · rintro ⟨j, hj, hw, rfl⟩
      have hjeq : hc.choose = j := funext fun ℓ => by
        by_contra hne
        exact Finset.disjoint_left.mp (P.A_disj_of_inBuckets hb ℓ hne) (hspec.2 ℓ) (hw ℓ)
      rw [hjeq]
  · constructor
    · intro h; cases h
    · rintro ⟨j, hj, hw, -⟩; exact absurd ⟨j, hj, hw⟩ hc

theorem theta_pos : 0 < P.theta := by
  unfold theta
  have hnum : 0 < P.Rel.card * ∏ ℓ : Fin h, P.a ℓ :=
    Nat.mul_pos P.Rel_nonempty.card_pos (Finset.prod_pos fun ℓ _ => P.a_pos ℓ)
  exact ENNReal.div_pos (Nat.cast_ne_zero.mpr hnum.ne')
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))

theorem round_success_eq (H : In X V 1 → V) (k : (Fin N → X) × (Fin N → V))
    (hk : k.2 = commit H k.1) (hb : InBuckets P.bucket k.1) :
    Pr{let w ← $ᵗ (Fin h → C)}[(P.constructionInj.search H k w).isSome] = P.theta := by
  classical
  change Pr{let w ← $ᵗ (Fin h → C)}[(P.segwitSearch H k w).isSome] = P.theta
  rw [prEvent_uniformSample_eq_card_div, Fintype.card_fun, Fintype.card_fin]
  have hf : (Finset.univ.filter fun w : Fin h → C => (P.segwitSearch H k w).isSome = true) =
      Finset.univ.filter fun w : Fin h → C => ∃ j ∈ P.Rel, ∀ ℓ, w ℓ ∈ P.A ℓ (k.1 (j ℓ)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists]
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨j, hj, hw, -⟩ := (P.search_eq_some_iff hk hb).mp hg
      exact ⟨j, hj, hw⟩
    · rintro ⟨j, hj, hw⟩
      exact ⟨_, (P.search_eq_some_iff hk hb).mpr ⟨j, hj, hw, rfl⟩⟩
  rw [hf, P.successful_card hb]
  simp [theta]

theorem round_success_ge :
    ∀ H, ∀ k ∈ support (P.constructionInj.base.keygen H),
      P.theta ≤ Pr{let w ← $ᵗ (Fin h → C)}[(P.constructionInj.search H k w).isSome] := by
  intro H k hk
  change k ∈ support (do let x ← bucketSecrets P.bucket; return (x, commit H x)) at hk
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hk
  obtain ⟨x, hx, rfl⟩ := hk
  exact (P.round_success_eq H (x, commit H x) rfl (bucketSecrets_inBuckets P.bucket x hx)).ge

/-- **Proposition 3, Case 1 (`SimOne`) inside `Script.Construction`:**
    PQSB-SegWit search is `1`-simulatable by `P.simulator` (with `Qs = 0` queries to `H`). -/
theorem simulatable : P.constructionInj.Simulatable P.simulator 1 := by
  classical
  have : NeZero P.Rel.card := ⟨Nat.ne_of_gt P.Rel_nonempty.card_pos⟩
  have : NeZero P.prodA := ⟨Nat.ne_of_gt P.prodA_pos⟩
  refine ⟨?_, ?_⟩
  · intro H k s hs
    unfold simulator at hs
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hs
    obtain ⟨idx, -, u, -, rfl⟩ := hs
    let j := (P.Rel.equivFin.symm idx).val
    let sel := combineSel j (P.tags j)
    let sigs := fun i => P.baseScheme.sign H k i (sel i)
    let xs : Fin h → X := fun ℓ => (revealedSecret (sigs (Fin.castAdd c ℓ))).getD P.defaultX
    let w : Fin h → C := ((P.piAEquiv xs).symm u).val
    refine ⟨(sel, sigs), w, ?_⟩
    exact requestAll_run P.baseScheme (fun _ _ _ => rfl) H k sel _
  · intro H k E
    by_cases hcond : k.2 = commit H k.1 ∧ InBuckets P.bucket k.1
    · rcases hcond with ⟨hk, hb⟩
      rw [one_mul, P.round_success_eq H k hk hb]
      have hlhs : Pr{let w ← $ᵗ (Fin h → C)}[
            ∃ g, P.constructionInj.search H k w = some g ∧ (g, w) ∈ E] =
          ((Finset.univ.filter fun w : Fin h → C =>
            ∃ g, P.segwitSearch H k w = some g ∧ (g, w) ∈ E).card : ℝ≥0∞) /
            ((Fintype.card C : ℝ≥0∞) ^ h) := by
        rw [prEvent_uniformSample_eq_card_div, Fintype.card_fun, Fintype.card_fin]
        simp [constructionInj]
      let mkOut : Fin P.Rel.card × Fin P.prodA → Payload N h c X V × (Fin h → C) :=
        fun p =>
          let j := (P.Rel.equivFin.symm p.1).val
          let sel := combineSel j (P.tags j)
          let w : Fin h → C := ((P.piAEquiv (fun ℓ => k.1 (j ℓ))).symm p.2).val
          ((sel, fun i => honestVal H k.1 (sel i).1 (sel i).2), w)
      have hsim : Pr{let s ← P.simulator (P.constructionInj.base.pk k)}[
            ∃ o ∈ P.constructionInj.simOut H k s, o ∈ E] =
          ((Finset.univ.filter fun p : Fin P.Rel.card × Fin P.prodA =>
            mkOut p ∈ E).card : ℝ≥0∞) / ((P.Rel.card * P.prodA : ℕ) : ℝ≥0∞) := by
        have hrew : Pr{let s ← P.simulator (P.constructionInj.base.pk k)}[
              ∃ o ∈ P.constructionInj.simOut H k s, o ∈ E] =
            Pr{let p ← $ᵗ (Fin P.Rel.card × Fin P.prodA)}[mkOut p ∈ E] := by
          unfold simulator
          simp only [prEvent_norm]
          rw [SampleableType.prEvent_uniformSample_prod]
          refine prEvent_bind_congr' _ _ _ fun idx => ?_
          refine prEvent_congr ($ᵗ Fin P.prodA) _ _ fun u => ?_
          simp only [Construction.simOut, constructionInj]
          rw [requestAll_run P.baseScheme (fun _ _ _ => rfl) H k]
          simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
          have hxs : (fun ℓ : Fin h =>
              (revealedSecret (P.baseScheme.sign H k (Fin.castAdd c ℓ)
                (combineSel (P.Rel.equivFin.symm idx).val (P.tags (P.Rel.equivFin.symm idx).val)
                  (Fin.castAdd c ℓ)))).getD P.defaultX) =
              (fun ℓ : Fin h => k.1 ((P.Rel.equivFin.symm idx).val ℓ)) := by
            funext ℓ
            simp only [combineSel_castAdd, baseScheme, HashChain.scheme,
              revealedSecret_honestVal_zero, Option.getD_some]
          have heq : ∀ (xs₁ xs₂ : Fin h → X), xs₁ = xs₂ →
              ((P.piAEquiv xs₁).symm u).val = ((P.piAEquiv xs₂).symm u).val := by
            rintro xs₁ _ rfl; rfl
          rw [heq _ _ hxs]
          rfl
        rw [hrew, prEvent_uniformSample_eq_card_div, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin]
      have hcard_eq :
          (Finset.univ.filter fun w : Fin h → C =>
            ∃ g, P.segwitSearch H k w = some g ∧ (g, w) ∈ E).card =
          (Finset.univ.filter fun p : Fin P.Rel.card × Fin P.prodA =>
            mkOut p ∈ E).card := by
        symm
        refine Finset.card_nbij (fun p => (mkOut p).2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          let j := (P.Rel.equivFin.symm p.1).val
          have hj : j ∈ P.Rel := (P.Rel.equivFin.symm p.1).property
          have hw : ∀ ℓ, (mkOut p).2 ℓ ∈ P.A ℓ (k.1 (j ℓ)) :=
            Fintype.mem_piFinset.mp ((P.piAEquiv (fun ℓ => k.1 (j ℓ))).symm p.2).property
          exact ⟨(mkOut p).1, (P.search_eq_some_iff hk hb).mpr ⟨j, hj, hw, rfl⟩, hp⟩
        · intro p₁ _ p₂ _ heq
          have hj₁ : (P.Rel.equivFin.symm p₁.1).val = (P.Rel.equivFin.symm p₂.1).val := by
            funext ℓ
            have h1 := Fintype.mem_piFinset.mp
              ((P.piAEquiv (fun ℓ => k.1 ((P.Rel.equivFin.symm p₁.1).val ℓ))).symm p₁.2).property ℓ
            have h2 := Fintype.mem_piFinset.mp
              ((P.piAEquiv (fun ℓ => k.1 ((P.Rel.equivFin.symm p₂.1).val ℓ))).symm p₂.2).property ℓ
            have hwℓ : ((P.piAEquiv (fun ℓ => k.1 ((P.Rel.equivFin.symm p₁.1).val ℓ))).symm p₁.2).val ℓ =
                ((P.piAEquiv (fun ℓ => k.1 ((P.Rel.equivFin.symm p₂.1).val ℓ))).symm p₂.2).val ℓ :=
              congrFun heq ℓ
            by_contra hne
            exact Finset.disjoint_left.mp (P.A_disj_of_inBuckets hb ℓ hne) h1 (hwℓ ▸ h2)
          have hp1 : p₁.1 = p₂.1 := P.Rel.equivFin.symm.injective (Subtype.ext hj₁)
          cases p₁ with | mk i₁ u₁ =>
          cases p₂ with | mk i₂ u₂ =>
          dsimp only at hp1
          subst hp1
          congr 1
          exact (P.piAEquiv _).symm.injective (Subtype.ext heq)
        · intro w hw
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          obtain ⟨g, hg, hE⟩ := hw
          obtain ⟨j, hj, hwA, rfl⟩ := (P.search_eq_some_iff hk hb).mp hg
          let idx : Fin P.Rel.card := P.Rel.equivFin ⟨j, hj⟩
          let u : Fin P.prodA := P.piAEquiv (fun ℓ => k.1 (j ℓ)) ⟨w, Fintype.mem_piFinset.mpr hwA⟩
          have hpi : ∀ (xs₁ xs₂ : Fin h → X)
              (hw₁ : w ∈ Fintype.piFinset fun ℓ => P.A ℓ (xs₁ ℓ)),
              xs₁ = xs₂ → ((P.piAEquiv xs₂).symm (P.piAEquiv xs₁ ⟨w, hw₁⟩)).val = w := by
            rintro xs₁ _ hw₁ rfl; simp
          have hmk : mkOut (idx, u) =
              ((combineSel j (P.tags j),
                fun i => honestVal H k.1 (combineSel j (P.tags j) i).1
                  (combineSel j (P.tags j) i).2), w) := by
            dsimp only [mkOut, idx, u]
            refine Prod.ext ?_ (hpi _ _ _ ?_)
            · simp
            · funext ℓ; simp
          refine ⟨(idx, u), ?_, by dsimp only; rw [hmk]⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hmk]
          exact hE
      rw [hlhs, hsim, hcard_eq]
      unfold theta prodA
      have hM0 : ((P.Rel.card * ∏ ℓ : Fin h, P.a ℓ : ℕ) : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_pos P.Rel_nonempty.card_pos P.prodA_pos).ne'
      have hMtop : ((P.Rel.card * ∏ ℓ : Fin h, P.a ℓ : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      calc _ = ((Finset.univ.filter fun p : Fin P.Rel.card × Fin P.prodA =>
              mkOut p ∈ E).card : ℝ≥0∞) * ((Fintype.card C : ℝ≥0∞) ^ h)⁻¹ := rfl
        _ = ((P.Rel.card * ∏ ℓ : Fin h, P.a ℓ : ℕ) : ℝ≥0∞) * ((Fintype.card C : ℝ≥0∞) ^ h)⁻¹ *
              (((Finset.univ.filter fun p : Fin P.Rel.card × Fin P.prodA =>
                mkOut p ∈ E).card : ℝ≥0∞) *
                ((P.Rel.card * ∏ ℓ : Fin h, P.a ℓ : ℕ) : ℝ≥0∞)⁻¹) := by
              rw [mul_comm (((P.Rel.card * ∏ ℓ : Fin h, P.a ℓ : ℕ) : ℝ≥0∞)) _, mul_assoc,
                ← mul_assoc ((P.Rel.card * ∏ ℓ : Fin h, P.a ℓ : ℕ) : ℝ≥0∞),
                mul_comm ((P.Rel.card * ∏ ℓ : Fin h, P.a ℓ : ℕ) : ℝ≥0∞) _,
                mul_assoc _ ((P.Rel.card * ∏ ℓ : Fin h, P.a ℓ : ℕ) : ℝ≥0∞) _,
                ENNReal.mul_inv_cancel hM0 hMtop, mul_one, mul_comm]
        _ ≤ _ := le_rfl
    · have hzero : Pr{let w ← $ᵗ (Fin h → C)}[
          ∃ g, P.constructionInj.search H k w = some g ∧ (g, w) ∈ E] = 0 :=
        prEvent_eq_zero_of_forall_not _ _ fun w ⟨g, hg, _⟩ => by
          change P.segwitSearch H k w = some g at hg
          simp [segwitSearch, hcond] at hg
      rw [hzero]
      exact zero_le

/-- **Arrangement-capped ForgerBound for PQSB-SegWit:**
    `c_inj.ForgerBound (μ · (∏ ℓ, a_adv ℓ) / |C|^h)`. -/
theorem forgerBound : P.constructionInj.ForgerBound P.alpha := by
  classical
  intro H k g₀ ⟨w₀, hw₀⟩
  by_cases hpk : Function.Injective k.2
  · have hcond : k.2 = commit H k.1 ∧ InBuckets P.bucket k.1 := by
      change P.segwitSearch H k w₀ = some g₀ at hw₀
      unfold segwitSearch at hw₀
      split_ifs at hw₀ with h
      · exact h
    rcases hcond with ⟨hk, hb⟩
    obtain ⟨j₀, hj₀, -, hg₀⟩ := (P.search_eq_some_iff hk hb).mp hw₀
    let S_arr : Finset (Fin h → Fin N) := Finset.univ.filter fun es =>
      ∃ n : Fin (h + c) → Sel N 1,
        P.adm n = true ∧
        (∀ ℓ : Fin h, (n (Fin.castAdd c ℓ)).1 = es ℓ ∧ (n (Fin.castAdd c ℓ)).2 = ⟨0, by omega⟩) ∧
        (∀ ℓ : Fin h, ∃ ℓ' : Fin h, es ℓ = j₀ ℓ') ∧
        (∀ m : Fin c, (∃ ℓ' : Fin h, (n (Fin.natAdd h m)).1 = j₀ ℓ') ∨
          (∃ m' : Fin c, (n (Fin.natAdd h m)).1 = P.tags j₀ m'))
    have hsub : Pr{let w ← $ᵗ (Fin h → C)}[
          ∃ g, P.constructionInj.check (P.constructionInj.base.pk k) w g = true ∧
            P.constructionInj.base.verify H (P.constructionInj.base.pk k)
              (P.constructionInj.baseOf g).1 (P.constructionInj.baseOf g).2 = true ∧
            P.constructionInj.baseOf g ∈
              P.constructionInj.base.mall H (P.constructionInj.base.pk k)
                (P.constructionInj.full g₀)] ≤
        Pr{let w ← $ᵗ (Fin h → C)}[
          ∃ es ∈ S_arr, ∀ ℓ : Fin h, w ℓ ∈ P.A_adv ℓ (k.1 (es ℓ))] := by
      refine prEvent_mono _ _ _ fun w ⟨g, hchk, _, hmall⟩ => ?_
      have hchkRaw : ∀ ℓ : Fin h, ∃ x : X,
          revealedSecret (g.2 (Fin.castAdd c ℓ)) = some x ∧ w ℓ ∈ P.A_adv ℓ x := by
        simp only [constructionInj, checkInj, checkRaw, Bool.and_eq_true, decide_eq_true_eq] at hchk
        exact hchk.2
      have hmall' : (g.1, g.2) ∈ P.baseScheme.mall H (commit H k.1)
          (fun j => some (g₀.1 j, g₀.2 j)) := by
        unfold Construction.full at hmall
        simpa only [constructionInj, baseScheme, HashChain.pk_eq, hk, id_eq, Prod.mk.eta] using hmall
      have hs₀ : ∀ i, g₀.2 i = honestVal H k.1 (g₀.1 i).1 (g₀.1 i).2 := by
        rw [hg₀]; intro i; rfl
      have hder := hashChain_mall_entry_le (bucketSecrets P.bucket) (fun _ _ _ => true)
        P.adm (Nat.add_pos_left P.hh c) H k.1 (hk ▸ hpk) g₀.1 g₀.2 hs₀ g.1 g.2 hmall'
      let es : Fin h → Fin N := fun ℓ => (g.1 (Fin.castAdd c ℓ)).1
      refine ⟨es, ?_, ?_⟩
      · simp only [S_arr, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨g.1, hder.1, fun ℓ => ⟨rfl, P.adm_depths g.1 hder.1 ℓ⟩, ?_, ?_⟩
        · intro ℓ
          obtain ⟨-, j, hj1, hj2⟩ := hder.2 (Fin.castAdd c ℓ)
          rw [P.adm_depths g.1 hder.1 ℓ] at hj2
          rw [hg₀] at hj1 hj2
          cases j using Fin.addCases with
          | left ℓ' =>
            simp only [combineSel_castAdd] at hj1
            exact ⟨ℓ', hj1⟩
          | right m' =>
            simp only [combineSel_natAdd] at hj2
            exact absurd hj2 (Nat.not_succ_le_zero 0)
        · intro m
          obtain ⟨-, j, hj1, -⟩ := hder.2 (Fin.natAdd h m)
          rw [hg₀] at hj1
          cases j using Fin.addCases with
          | left ℓ' =>
            simp only [combineSel_castAdd] at hj1
            exact Or.inl ⟨ℓ', hj1⟩
          | right m' =>
            simp only [combineSel_natAdd] at hj1
            exact Or.inr ⟨m', hj1⟩
      · intro ℓ
        obtain ⟨x, hxrev, hwx⟩ := hchkRaw ℓ
        have hval := (hder.2 (Fin.castAdd c ℓ)).1
        rw [P.adm_depths g.1 hder.1 ℓ] at hval
        rw [hval, revealedSecret_honestVal_zero] at hxrev
        cases Option.some.inj hxrev
        exact hwx
    refine hsub.trans ?_
    rw [prEvent_uniformSample_eq_card_div, Fintype.card_fun, Fintype.card_fin]
    have hcard : (Finset.univ.filter fun w : Fin h → C =>
          ∃ es ∈ S_arr, ∀ ℓ : Fin h, w ℓ ∈ P.A_adv ℓ (k.1 (es ℓ))).card ≤
        P.μ * ∏ ℓ : Fin h, P.a_adv ℓ := by
      have hset : (Finset.univ.filter fun w : Fin h → C =>
            ∃ es ∈ S_arr, ∀ ℓ : Fin h, w ℓ ∈ P.A_adv ℓ (k.1 (es ℓ))) =
          S_arr.biUnion fun es => Fintype.piFinset fun ℓ => P.A_adv ℓ (k.1 (es ℓ)) := by
        ext w; simp [Fintype.mem_piFinset]
      rw [hset]
      calc (S_arr.biUnion fun es => Fintype.piFinset fun ℓ => P.A_adv ℓ (k.1 (es ℓ))).card
          ≤ ∑ es ∈ S_arr, (Fintype.piFinset fun ℓ => P.A_adv ℓ (k.1 (es ℓ))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _es ∈ S_arr, ∏ ℓ : Fin h, P.a_adv ℓ := by
            refine Finset.sum_le_sum fun es _ => ?_
            rw [Fintype.card_piFinset]
            exact Finset.prod_le_prod fun ℓ _ => P.A_adv_card ℓ (k.1 (es ℓ))
        _ = S_arr.card * ∏ ℓ : Fin h, P.a_adv ℓ := by simp
        _ ≤ P.μ * ∏ ℓ : Fin h, P.a_adv ℓ :=
            Nat.mul_le_mul_right _ (P.arr_cap j₀ hj₀)
    unfold alpha
    rw [Nat.cast_pow]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr hcard) _
  · have hzero : Pr{let w ← $ᵗ (Fin h → C)}[
        ∃ g, P.constructionInj.check (P.constructionInj.base.pk k) w g = true ∧
          P.constructionInj.base.verify H (P.constructionInj.base.pk k)
            (P.constructionInj.baseOf g).1 (P.constructionInj.baseOf g).2 = true ∧
          P.constructionInj.baseOf g ∈
            P.constructionInj.base.mall H (P.constructionInj.base.pk k)
              (P.constructionInj.full g₀)] = 0 :=
      prEvent_eq_zero_of_forall_not _ _ fun w ⟨g, hchk, _, _⟩ => by
        simp only [constructionInj, checkInj, baseScheme, HashChain.pk_eq, Bool.and_eq_true,
          decide_eq_true_eq] at hchk
        exact hpk hchk.1
    rw [hzero]
    exact zero_le

/-- **End-to-End PQSB-SegWit One-Time Unforgeability (Finite Cap `T ≥ 1`, Unrestricted Verifier):**
    Stitches together `Script.Construction` (Theorem 2, `unforgeable_uniform`) +
    `Malleable.HashChain` (Proposition 1, `d = 1`, `E = 2N` links) +
    `bucketSecrets` (`ε = |B|⁻¹`, strict injectivity) + `SimOne` (`Γ = 1, Qs = 0`) +
    arrangement-capped `ForgerBound` (`α = μ · ∏ a_adv / |C|^h`) + keygen collision lift. -/
theorem pqsb_segwit_end_to_end_finite {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] [Nonempty R]
    (T Qc Qh : ℕ) (hT : 0 < T)
    (adv : Introspection.Script.Adversary (In X V 1) V (Fin N → V) M R (Fin h → C)
      (Payload N h c X V))
    (hQc : ∀ p, ∀ a ∈ support (adv p), a.Within Qc)
    (hQh : ∀ p, ∀ a ∈ support (adv p), a.HashWithin Qh) :
    let E := N * 2
    let baseBound :=
      (Qh + 1 : ℝ≥0∞) * (E : ℝ≥0∞) * (2 * (Fintype.card V : ℝ≥0∞)⁻¹ + (Fintype.card B : ℝ≥0∞)⁻¹) +
        ((E.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹
    P.constructionRaw.advantage T adv ≤
      (1 + (1 - P.theta) ^ T) * baseBound +
      (Qc * P.theta⁻¹ + P.theta⁻¹ * P.theta⁻¹ : ℝ≥0∞) / Fintype.card R +
      (Qc + 1 : ℝ≥0∞) * P.alpha +
      (2 : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  intro E baseBound
  have hinj := bucketSecrets_injective P.bucket P.bucket_disj
  have hguess := bucketSecrets_guessBound P.bucket P.bucket_disj
  have hB1_within : ∀ p, ∀ t ∈ support (P.constructionInj.simReduction P.simulator adv p),
      t.Within Qh := by
    simpa only [add_zero] using
      P.constructionInj.simReduction_within P.simulator adv Qh 0 hQh P.simulator_within_zero
  have hB2_within : ∀ p, ∀ t ∈ support (P.constructionInj.botReduction adv p),
      t.Within Qh :=
    P.constructionInj.botReduction_within adv Qh hQh
  have hB1 : Malleable.advantage P.baseScheme (P.constructionInj.simReduction P.simulator adv) ≤
      baseBound :=
    HashChain.advantage_le_of_injective (bucketSecrets P.bucket) (fun _ _ _ => true)
      P.adm (Nat.add_pos_left P.hh c) (Fintype.card B : ℝ≥0∞)⁻¹ hguess hinj _ Qh hB1_within
  have hB2 : Malleable.advantage P.baseScheme (P.constructionInj.botReduction adv) ≤ baseBound :=
    HashChain.advantage_le_of_injective (bucketSecrets P.bucket) (fun _ _ _ => true)
      P.adm (Nat.add_pos_left P.hh c) (Fintype.card B : ℝ≥0∞)⁻¹ hguess hinj _ Qh hB2_within
  have hmain := P.constructionInj.unforgeable_uniform P.simulator P.alpha 1 P.theta
    P.forgerBound P.simulatable P.round_success_ge T Qc hT adv hQc
  have hlift := advantage_raw_le_inj_add_collision (bucketSecrets P.bucket) hinj
    (fun _ _ _ => true) P.adm (Nat.add_pos_left P.hh c)
    P.constructionRaw P.constructionInj rfl rfl rfl rfl
    (fun p w g hp => by simp [constructionRaw, constructionInj, checkInj, hp]) T adv
  calc P.constructionRaw.advantage T adv
      ≤ P.constructionInj.advantage T adv +
          ((1 + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := hlift
    _ ≤ (1 * Malleable.advantage P.baseScheme (P.constructionInj.simReduction P.simulator adv) +
          (1 - P.theta) ^ T * Malleable.advantage P.baseScheme (P.constructionInj.botReduction adv) +
          (Qc * P.theta⁻¹ + P.theta⁻¹ * P.theta⁻¹ : ℝ≥0∞) / Fintype.card R +
          (Qc + 1 : ℝ≥0∞) * P.alpha) +
          (2 : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
        exact add_le_add hmain (by norm_num)
    _ ≤ (1 * baseBound + (1 - P.theta) ^ T * baseBound +
          (Qc * P.theta⁻¹ + P.theta⁻¹ * P.theta⁻¹ : ℝ≥0∞) / Fintype.card R +
          (Qc + 1 : ℝ≥0∞) * P.alpha) +
          (2 : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
        gcongr
    _ = _ := by ring

/-- **End-to-End PQSB-SegWit One-Time Unforgeability (Unbounded `T → ∞`, No `B₂` Term):**
    Since `0 < P.theta`, the `T → ∞` limit eliminates the `B₂` timeout term completely. -/
theorem pqsb_segwit_end_to_end_unbounded {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] [Nonempty R]
    (Qc Qh : ℕ)
    (adv : Introspection.Script.Adversary (In X V 1) V (Fin N → V) M R (Fin h → C)
      (Payload N h c X V))
    (hQc : ∀ p, ∀ a ∈ support (adv p), a.Within Qc)
    (hQh : ∀ p, ∀ a ∈ support (adv p), a.HashWithin Qh) :
    let E := N * 2
    let baseBound :=
      (Qh + 1 : ℝ≥0∞) * (E : ℝ≥0∞) * (2 * (Fintype.card V : ℝ≥0∞)⁻¹ + (Fintype.card B : ℝ≥0∞)⁻¹) +
        ((E.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹
    P.constructionRaw.unboundedAdvantage adv ≤
      baseBound +
      (Qc * P.theta⁻¹ + P.theta⁻¹ * P.theta⁻¹ : ℝ≥0∞) / Fintype.card R +
      (Qc + 1 : ℝ≥0∞) * P.alpha +
      (2 : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  intro E baseBound
  have hinj := bucketSecrets_injective P.bucket P.bucket_disj
  have hguess := bucketSecrets_guessBound P.bucket P.bucket_disj
  have hB1_within : ∀ p, ∀ t ∈ support (P.constructionInj.simReduction P.simulator adv p),
      t.Within Qh := by
    simpa only [add_zero] using
      P.constructionInj.simReduction_within P.simulator adv Qh 0 hQh P.simulator_within_zero
  have hB1 : Malleable.advantage P.baseScheme (P.constructionInj.simReduction P.simulator adv) ≤
      baseBound :=
    HashChain.advantage_le_of_injective (bucketSecrets P.bucket) (fun _ _ _ => true)
      P.adm (Nat.add_pos_left P.hh c) (Fintype.card B : ℝ≥0∞)⁻¹ hguess hinj _ Qh hB1_within
  have hmain := P.constructionInj.unforgeable_unbounded P.simulator P.alpha 1 P.theta
    P.forgerBound P.simulatable P.theta_pos P.round_success_ge Qc adv hQc
  have hlift := unboundedAdvantage_raw_le_inj_add_collision (bucketSecrets P.bucket) hinj
    (fun _ _ _ => true) P.adm (Nat.add_pos_left P.hh c)
    P.constructionRaw P.constructionInj rfl rfl rfl rfl
    (fun p w g hp => by simp [constructionRaw, constructionInj, checkInj, hp]) adv
  calc P.constructionRaw.unboundedAdvantage adv
      ≤ P.constructionInj.unboundedAdvantage adv +
          ((1 + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := hlift
    _ ≤ (1 * Malleable.advantage P.baseScheme (P.constructionInj.simReduction P.simulator adv) +
          (Qc * P.theta⁻¹ + P.theta⁻¹ * P.theta⁻¹ : ℝ≥0∞) / Fintype.card R +
          (Qc + 1 : ℝ≥0∞) * P.alpha) +
          (2 : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
        exact add_le_add hmain (by norm_num)
    _ ≤ (1 * baseBound +
          (Qc * P.theta⁻¹ + P.theta⁻¹ * P.theta⁻¹ : ℝ≥0∞) / Fintype.card R +
          (Qc + 1 : ℝ≥0∞) * P.alpha) +
          (2 : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
        gcongr
    _ = _ := by rw [one_mul]

end SegWitParams
end SegWit

/-! ## 5. Concrete PQSB-Legacy Instantiation (`SimSubset`, shared `auxPool`, depth-ordered `μ = 1`) -/

section Legacy

/-- First index `s : Fin m` satisfying `p s`, or `none`. -/
def firstFin {m : ℕ} (p : Fin m → Bool) : Option (Fin m) :=
  (List.finRange m).find? p

theorem firstFin_eq_some_iff {m : ℕ} (p : Fin m → Bool) (t : Fin m) :
    firstFin p = some t ↔ p t = true ∧ ∀ s : Fin m, s < t → p s = false := by
  unfold firstFin
  constructor
  · intro h
    refine ⟨List.find?_some h, fun s hs => ?_⟩
    have hidx := List.find?_eq_some_iff_append.mp h
    obtain ⟨_, as, bs, heq, hnone⟩ := hidx
    have hmem : s ∈ as := by
      have hsub : ∀ l : List (Fin m), l.Pairwise (· < ·) →
          ∀ as bs, l = as ++ t :: bs → s ∈ l → s < t → s ∈ as := by
        intro l hpw as bs hl hsl hlt
        rw [hl] at hpw hsl
        rcases List.mem_append.mp hsl with h1 | h2
        · exact h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact absurd hlt (lt_irrefl _)
          · have hpw2 := (List.pairwise_append.mp hpw).2.1
            have hlt2 := (List.pairwise_cons.mp hpw2).1 s h3
            exact absurd (lt_trans hlt hlt2) (lt_irrefl _)
      exact hsub (List.finRange m) (List.pairwise_lt_finRange m) as bs heq
        (List.mem_finRange s) hs
    exact Bool.eq_false_iff.mpr (fun ht => by simpa [ht] using hnone s hmem)
  · rintro ⟨ht, hlt⟩
    rw [List.find?_eq_some_iff_append]
    refine ⟨ht, (List.finRange m).take t.val, (List.finRange m).drop (t.val + 1), ?_, ?_⟩
    · have hget : (List.finRange m)[t.val]'(by simp) = t := by simp
      conv_lhs => rw [← List.take_append_drop t.val (List.finRange m)]
      congr 1
      rw [List.drop_eq_getElem_cons (by simp), hget]
    · intro s hs
      have hmem : s.val < t.val := by
        obtain ⟨k, hk, hsk⟩ := List.mem_iff_getElem.mp hs
        have hlen : k < t.val := by simp [List.length_take] at hk; exact hk
        have hsval : s.val = k := by
          rw [← hsk]
          simp [List.getElem_take]
        omega
      simp [hlt s hmem]

/-- Counting lemma for `SimSubset`: the number of functions `c : α → C` having at least one
    coordinate in `U ⊆ univ` landing in `S : Finset C` is
    `(|C|^|U| - (|C| - |S|)^|U|) * |C|^(|α| - |U|)`. -/
theorem card_exists_mem_on_subset {α C : Type} [Fintype α] [DecidableEq α] [Fintype C] [DecidableEq C]
    (U : Finset α) (S : Finset C) :
    (Finset.univ.filter fun c : α → C => ∃ a ∈ U, c a ∈ S).card =
      (Fintype.card C ^ U.card - (Fintype.card C - S.card) ^ U.card) *
        Fintype.card C ^ (Fintype.card α - U.card) := by
  have hcompl : (Finset.univ.filter fun c : α → C => ∃ a ∈ U, c a ∈ S)ᶜ =
      Fintype.piFinset fun a : α => if a ∈ U then Sᶜ else Finset.univ := by
    ext c
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and,
      Fintype.mem_piFinset]
    constructor
    · intro h a
      split_ifs with ha
      · exact Finset.mem_compl.mpr (h a ha)
      · exact Finset.mem_univ _
    · intro h a ha
      have := h a
      simp only [ha, ↓reduceIte, Finset.mem_compl] at this
      exact this
  have hprod : (Fintype.piFinset fun a : α => if a ∈ U then Sᶜ else Finset.univ).card =
      (Fintype.card C - S.card) ^ U.card * Fintype.card C ^ (Fintype.card α - U.card) := by
    rw [Fintype.card_piFinset, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a => a ∈ U)]
    have h1 : (∏ x ∈ Finset.univ.filter (fun a : α => a ∈ U),
          (if x ∈ U then Sᶜ else Finset.univ).card) = (Fintype.card C - S.card) ^ U.card := by
      have hfu : Finset.univ.filter (fun a : α => a ∈ U) = U := by ext a; simp
      rw [hfu]
      calc ∏ x ∈ U, (if x ∈ U then Sᶜ else Finset.univ).card
          = ∏ _x ∈ U, (Fintype.card C - S.card) := Finset.prod_congr rfl fun x hx => by
            simp [hx, Finset.card_compl]
        _ = (Fintype.card C - S.card) ^ U.card := by simp
    have h2 : (∏ x ∈ Finset.univ.filter (fun a : α => a ∉ U),
          (if x ∈ U then Sᶜ else Finset.univ).card) =
        Fintype.card C ^ (Fintype.card α - U.card) := by
      have hfc : Finset.univ.filter (fun a : α => a ∉ U) = Uᶜ := by ext a; simp
      rw [hfc]
      calc ∏ x ∈ Uᶜ, (if x ∈ U then Sᶜ else Finset.univ).card
          = ∏ _x ∈ Uᶜ, Fintype.card C := Finset.prod_congr rfl fun x hx => by
            simp [Finset.mem_compl.mp hx]
        _ = Fintype.card C ^ Uᶜ.card := by simp
        _ = Fintype.card C ^ (Fintype.card α - U.card) := by rw [Finset.card_compl]
    rw [h1, h2]
  have h1 := Finset.card_compl (Finset.univ.filter fun c : α → C => ∃ a ∈ U, c a ∈ S)
  rw [hcompl, hprod, Fintype.card_fun] at h1
  have hUle : U.card ≤ Fintype.card α := Finset.card_le_univ U
  have hpow : Fintype.card C ^ Fintype.card α =
      Fintype.card C ^ U.card * Fintype.card C ^ (Fintype.card α - U.card) := by
    rw [← pow_add, Nat.add_sub_of_le hUle]
  have hle : (Fintype.card C - S.card) ^ U.card ≤ Fintype.card C ^ U.card :=
    Nat.pow_le_pow_left (Nat.sub_le _ _) _
  have hcard_le : (Finset.univ.filter fun c : α → C => ∃ a ∈ U, c a ∈ S).card ≤
      Fintype.card C ^ Fintype.card α := by
    calc _ ≤ (Finset.univ : Finset (α → C)).card := Finset.card_filter_le _ _
      _ = Fintype.card C ^ Fintype.card α := by simp
  rw [Nat.sub_mul, ← hpow]
  omega

/-- Subsets of `auxPool` of size `s`. -/
abbrev PoolSubset {N : ℕ} (auxPool : Finset (Fin N)) (s : ℕ) :=
  { S : Finset (Fin N) // S ⊆ auxPool ∧ S.card = s }

/-- Independent per-slot challenge space for PQSB-Legacy: for each slot `i : Fin k` and every
    `t i`-element subset `S ⊆ auxPool`, an independent challenge `w.slot i S : C`.
    (For slot 0 with `t 0 = 0`, `PoolSubset auxPool 0 = {∅}` has cardinality `1`, giving a single
    challenge `C`.) -/
@[ext]
structure LegacyChal {N : ℕ} (k : ℕ) (auxPool : Finset (Fin N)) (t : Fin k → ℕ) (C : Type) where
  slot : ∀ i : Fin k, PoolSubset auxPool (t i) → C

def LegacyChal.equiv {N : ℕ} (k : ℕ) (auxPool : Finset (Fin N)) (t : Fin k → ℕ) (C : Type) :
    LegacyChal k auxPool t C ≃ ∀ i : Fin k, PoolSubset auxPool (t i) → C where
  toFun := LegacyChal.slot
  invFun := LegacyChal.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeLegacyChal {N : ℕ} {k : ℕ} {auxPool : Finset (Fin N)} {t : Fin k → ℕ}
    {C : Type} [Fintype C] : Fintype (LegacyChal k auxPool t C) :=
  Fintype.ofEquiv _ (LegacyChal.equiv k auxPool t C).symm

instance instDecidableEqLegacyChal {N : ℕ} {k : ℕ} {auxPool : Finset (Fin N)} {t : Fin k → ℕ}
    {C : Type} [DecidableEq C] : DecidableEq (LegacyChal k auxPool t C) :=
  (LegacyChal.equiv k auxPool t C).decidableEq

noncomputable instance instSampleableTypeLegacyChal {N : ℕ} {k : ℕ} {auxPool : Finset (Fin N)}
    {t : Fin k → ℕ} {C : Type} [Fintype C] [Nonempty C] :
    SampleableType (LegacyChal k auxPool t C) :=
  have : Nonempty (LegacyChal k auxPool t C) := ⟨⟨fun _ _ => Classical.arbitrary C⟩⟩
  SampleableType.ofFintype (LegacyChal k auxPool t C)

theorem card_legacyChal {N : ℕ} {k : ℕ} {auxPool : Finset (Fin N)} {t : Fin k → ℕ}
    {C : Type} [Fintype C] :
    Fintype.card (LegacyChal k auxPool t C) =
      ∏ i : Fin k, Fintype.card C ^ Fintype.card (PoolSubset auxPool (t i)) := by
  rw [Fintype.card_congr (LegacyChal.equiv k auxPool t C), Fintype.card_pi]
  simp

/-- Parameters of a concrete PQSB-Legacy lock (Paper §6.2):
    - `d + 1`-link hash chains (`d = 2` for 4-slot PQSB-legacy with `t = ![0, t₁, t₂, t₃]`),
    - `k` slots with pairwise-disjoint scalar index sets `I i`,
    - a single shared `K`-element auxiliary pool `auxPool : Finset (Fin N)` disjoint from every
      scalar list `I i` (so `N = (∑ |I_i|) + K`, e.g., `356` for 124-bit main),
    - auxiliary subset sizes `t : Fin k → ℕ` with `∑ i, t i ≤ auxPool.card`, opened at strictly
      increasing chain depths `auxDepth : Fin k → Fin (d + 1)` across slots with `t i > 0`,
      forcing `μ = 1` via `HashChain` forward-derivation + `aux_selection_fixed`,
    - secret-dependent equal-sized honest acceptance sets `A i x` (disjoint across distinct
      buckets in `I i`) and relaxed verifier acceptance sets `A_adv i x` of size `≤ a_adv i`.

    Models independent per-slot subset-hash oracles `(i, S) ↦ C` (matching distinct-subset-size
    rows such as `(3,4,5)`; equal-subset-size `(4,4,4)` correlation is bounded separately in
    `pqsb-lean/PQSB/PaperBounds.lean`). -/
structure LegacyParams (N k d : ℕ) (X V B C : Type)
    [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [SampleableType V]
    [Fintype B] [DecidableEq B] [SampleableType B] [Nonempty B]
    [Fintype C] [DecidableEq C] [SampleableType C] [Nonempty C] where
  hk : 0 < k
  bucket : Fin N → B → X
  bucket_disj : ∀ e₁ b₁ e₂ b₂, bucket e₁ b₁ = bucket e₂ b₂ → e₁ = e₂ ∧ b₁ = b₂
  /-- Disjoint scalar index sets `I i` for each slot `i : Fin k`. -/
  I : Fin k → Finset (Fin N)
  I_nonempty : ∀ i, (I i).Nonempty
  I_disj : ∀ i j, i ≠ j → Disjoint (I i) (I j)
  /-- Single shared `K`-element auxiliary commitment pool, disjoint from all scalar lists. -/
  auxPool : Finset (Fin N)
  auxPool_disj : ∀ i, Disjoint (I i) auxPool
  /-- Number of auxiliary commitments opened by slot `i` (`t 0 = 0` for slot 0). -/
  t : Fin k → ℕ
  t_sum_le : ∑ i : Fin k, t i ≤ auxPool.card
  /-- Chain opening depth for slot `i`'s auxiliary subset (strictly increasing across slots
      with `t i > 0`, e.g., depths `0, 1, 2` for slots `1, 2, 3` in `d = 2` chains). -/
  auxDepth : Fin k → Fin (d + 1)
  auxDepth_mono : ∀ i j : Fin k, 0 < t i → 0 < t j → i < j → auxDepth i < auxDepth j
  /-- Secret-dependent equal-sized honest acceptance sets `A i x` of card `a i`. -/
  A : Fin k → X → Finset C
  a : Fin k → ℕ
  a_pos : ∀ i, 0 < a i
  A_card : ∀ i x, (A i x).card = a i
  A_disj : ∀ i e₁ b₁ e₂ b₂, e₁ ∈ I i → e₂ ∈ I i → e₁ ≠ e₂ →
    Disjoint (A i (bucket e₁ b₁)) (A i (bucket e₂ b₂))
  /-- Secret-dependent relaxed verifier acceptance sets `A_adv i x` of card `≤ a_adv i`. -/
  A_adv : Fin k → X → Finset C
  a_adv : Fin k → ℕ
  A_adv_card : ∀ i x, (A_adv i x).card ≤ a_adv i

namespace LegacyParams
variable {N k d : ℕ} {X V B C : Type}
variable [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [SampleableType V]
variable [Fintype B] [DecidableEq B] [SampleableType B] [Nonempty B]
variable [Fintype C] [DecidableEq C] [SampleableType C] [Nonempty C]
variable (L : LegacyParams N k d X V B C)

/-- Total number of auxiliary openings `∑ i, t i`. -/
abbrev numAux : ℕ := Fintype.card (Σ i : Fin k, Fin (L.t i))

/-- Canonical equivalence indexing all `∑ i, t i` auxiliary opening positions. -/
noncomputable def auxEquiv : (Σ i : Fin k, Fin (L.t i)) ≃ Fin L.numAux :=
  Fintype.equivFin (Σ i : Fin k, Fin (L.t i))

/-- Base-signature index of slot `i`'s scalar opening (depth `0`). -/
def scIdx (i : Fin k) : Fin (k + L.numAux) := Fin.castAdd L.numAux i

/-- Base-signature index of slot `i`'s `r`-th auxiliary opening (depth `L.auxDepth i`). -/
noncomputable def auxIdx (i : Fin k) (r : Fin (L.t i)) : Fin (k + L.numAux) :=
  Fin.natAdd k (L.auxEquiv ⟨i, r⟩)

/-- Inhabitant of `X` derived from `hk`, `I_nonempty`, and `[Nonempty B]`. -/
noncomputable def defaultX : X :=
  L.bucket (L.I_nonempty ⟨0, L.hk⟩).choose (Classical.arbitrary B)

/-- Subset type for slot `i`. -/
abbrev SubSet (i : Fin k) := PoolSubset L.auxPool (L.t i)

/-- Challenge type for PQSB-Legacy. -/
abbrev Chal := LegacyChal k L.auxPool L.t C

/-- Payload of PQSB-Legacy: exact `k + ∑ i, t i` base-signature selections and openings
    (`baseOf = id`, with no redundant metadata fields). -/
abbrev Payload :=
  (Fin (k + L.numAux) → Sel N d) × (Fin (k + L.numAux) → Val X V)

/-- Prefix sum `∑_{j < r} t j` of auxiliary elements consumed before slot `r`. -/
def prefixSum (r : ℕ) : ℕ :=
  ∑ j : Fin k, if j.val < r then L.t j else 0

theorem prefixSum_zero : L.prefixSum 0 = 0 := by
  simp [prefixSum]

theorem prefixSum_succ (i : Fin k) : L.prefixSum (i.val + 1) = L.prefixSum i.val + L.t i := by
  unfold prefixSum
  have hite : ∀ j : Fin k, (if j.val < i.val + 1 then L.t j else 0) =
      (if j.val < i.val then L.t j else 0) + (if j = i then L.t j else 0) := by
    intro j
    by_cases hlt : j.val < i.val
    · have hne : j ≠ i := fun h => by subst h; omega
      simp [hlt, hne, show j.val < i.val + 1 by omega]
    · by_cases heq : j = i
      · subst heq; simp
      · have hne : j.val ≠ i.val := fun h => heq (Fin.ext h)
        simp [hlt, heq, show ¬ (j.val < i.val + 1) by omega]
  simp_rw [hite, Finset.sum_add_distrib]
  simp

theorem prefixSum_le_total (r : ℕ) : L.prefixSum r ≤ ∑ j : Fin k, L.t j := by
  unfold prefixSum
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs <;> omega

theorem prefixSum_add_t_le (i : Fin k) : L.prefixSum i.val + L.t i ≤ L.auxPool.card := by
  rw [← L.prefixSum_succ i]
  exact (L.prefixSum_le_total (i.val + 1)).trans L.t_sum_le

/-- Number of available `t i`-element subsets of `auxPool \ used` at slot `i`:
    `m i = Nat.choose (|auxPool| - ∑_{j < i} t j) (t i)`. -/
def m (i : Fin k) : ℕ :=
  Nat.choose (L.auxPool.card - L.prefixSum i.val) (L.t i)

theorem m_pos (i : Fin k) : 0 < L.m i := by
  unfold m
  have hle : L.t i ≤ L.auxPool.card - L.prefixSum i.val := by
    have := L.prefixSum_add_t_le i; omega
  exact Nat.choose_pos hle

/-- Total number of `t i`-element subsets of `auxPool` (`M i = C(K, t i)`). -/
abbrev M (i : Fin k) : ℕ := Fintype.card (L.SubSet i)

/-- Partial pool usage state after slots `0, …, r - 1`. -/
abbrev PoolState (r : ℕ) :=
  { used : Finset (Fin N) // used ⊆ L.auxPool ∧ used.card = L.prefixSum r }

/-- Available subsets of `auxPool` for slot `i` disjoint from `used`. -/
def availSet (i : Fin k) (used : Finset (Fin N)) : Finset (L.SubSet i) :=
  Finset.univ.filter fun S => Disjoint S.val used

theorem card_availSet (i : Fin k) (u : L.PoolState i.val) :
    (L.availSet i u.val).card = L.m i := by
  unfold availSet m
  have hbij : (Finset.univ.filter fun S : L.SubSet i => Disjoint S.val u.val).card =
      ((L.auxPool \ u.val).powersetCard (L.t i)).card := by
    refine Finset.card_nbij (fun S => S.val) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard] at hS ⊢
      refine ⟨?_, S.2.2⟩
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨S.2.1 hx, Finset.disjoint_left.mp hS hx⟩
    · intro S₁ _ S₂ _ h; exact Subtype.ext h
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
      have hsub : T ⊆ L.auxPool := fun x hx => (Finset.mem_sdiff.mp (hT.1 hx)).1
      have hdisj : Disjoint T u.val := Finset.disjoint_left.mpr fun x hx =>
        (Finset.mem_sdiff.mp (hT.1 hx)).2
      exact ⟨⟨T, hsub, hT.2⟩, by simp [hdisj], rfl⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset u.2.1, u.2.2]

theorem m_le_M (i : Fin k) (u : L.PoolState i.val) : L.m i ≤ L.M i := by
  rw [← L.card_availSet i u]
  exact Finset.card_le_univ _

theorem m_le_M_uncond (i : Fin k) : L.m i ≤ L.M i := by
  unfold m M
  have hcard : Fintype.card (L.SubSet i) = Nat.choose L.auxPool.card (L.t i) := by
    have hbij : (Finset.univ : Finset (L.SubSet i)).card =
        (L.auxPool.powersetCard (L.t i)).card := by
      refine Finset.card_nbij (fun S => S.val) ?_ ?_ ?_
      · intro S _; exact Finset.mem_powersetCard.mpr S.2
      · intro S₁ _ S₂ _ h; exact Subtype.ext h
      · intro T hT
        obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.mp hT
        exact ⟨⟨T, h1, h2⟩, Finset.mem_univ _, rfl⟩
    simpa [Finset.card_powersetCard] using hbij
  rw [hcard]
  exact Nat.choose_le_choose (L.t i) (Nat.sub_le _ _)

/-- Inhabitant of `L.SubSet i` (guaranteed nonempty since `t i ≤ auxPool.card`). -/
noncomputable def defaultSubSet (i : Fin k) : L.SubSet i :=
  have hle : L.t i ≤ L.auxPool.card := by
    have := L.prefixSum_add_t_le i; omega
  have hne : (L.auxPool.powersetCard (L.t i)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_powersetCard]; exact Nat.choose_pos hle)
  ⟨hne.choose, Finset.mem_powersetCard.mp hne.choose_spec⟩

/-- Canonical enumeration `availSet i u ≃ Fin (L.m i)`. -/
noncomputable def availEquiv (i : Fin k) (u : L.PoolState i.val) :
    {S : L.SubSet i // S ∈ L.availSet i u.val} ≃ Fin (L.m i) :=
  (L.availSet i u.val).equivFinOfCardEq (L.card_availSet i u)

/-- Combine `k` scalar entries `ℓ` (depth `0`) and `∑ i, t i` auxiliary entries from `X`
    (at depths `L.auxDepth i`) into a `Fin (k + L.numAux)` selection vector. -/
noncomputable def auxSel (X : ∀ i : Fin k, L.SubSet i) : Fin L.numAux → Sel N d :=
  fun q =>
    let p := L.auxEquiv.symm q
    ((X p.1).val.orderEmbOfFin (X p.1).2.2 p.2, L.auxDepth p.1)

noncomputable def combineSel (ℓ : Fin k → Fin N) (X : ∀ i : Fin k, L.SubSet i) :
    Fin (k + L.numAux) → Sel N d :=
  Fin.addCases (fun i => (ℓ i, ⟨0, Nat.zero_lt_succ d⟩)) (L.auxSel X)

theorem combineSel_scIdx (ℓ : Fin k → Fin N) (X : ∀ i : Fin k, L.SubSet i) (i : Fin k) :
    L.combineSel ℓ X (L.scIdx i) = (ℓ i, ⟨0, Nat.zero_lt_succ d⟩) := by
  simp [combineSel, scIdx]

theorem combineSel_auxIdx (ℓ : Fin k → Fin N) (X : ∀ i : Fin k, L.SubSet i)
    (i : Fin k) (r : Fin (L.t i)) :
    L.combineSel ℓ X (L.auxIdx i r) = ((X i).val.orderEmbOfFin (X i).2.2 r, L.auxDepth i) := by
  dsimp only [combineSel, auxIdx]
  rw [Fin.addCases_right]
  dsimp only [auxSel]
  have hgeneral : ∀ p : (i : Fin k) × Fin (L.t i), p = ⟨i, r⟩ →
      ((X p.1).val.orderEmbOfFin (X p.1).2.2 p.2, L.auxDepth p.1) =
      ((X i).val.orderEmbOfFin (X i).2.2 r, L.auxDepth i) := by
    rintro _ rfl; rfl
  exact hgeneral _ (L.auxEquiv.symm_apply_apply ⟨i, r⟩)

/-- Auxiliary subset selected by a base-signature selection tuple `n` in slot `i`. -/
noncomputable def chosenSubset (n : Fin (k + L.numAux) → Sel N d) (i : Fin k) : Finset (Fin N) :=
  Finset.univ.image fun r : Fin (L.t i) => (n (L.auxIdx i r)).1

theorem chosenSubset_combineSel (ℓ : Fin k → Fin N) (X : ∀ i : Fin k, L.SubSet i) (i : Fin k) :
    L.chosenSubset (L.combineSel ℓ X) i = (X i).val := by
  unfold chosenSubset
  ext e
  simp only [Finset.mem_image, Finset.mem_univ, true_and, L.combineSel_auxIdx]
  constructor
  · rintro ⟨r, rfl⟩
    exact Finset.orderEmbOfFin_mem (X i).val (X i).2.2 r
  · intro he
    have hrange : Set.range ((X i).val.orderEmbOfFin (X i).2.2) = ((X i).val : Set (Fin N)) :=
      Finset.range_orderEmbOfFin (X i).val (X i).2.2
    have hmem : e ∈ Set.range ((X i).val.orderEmbOfFin (X i).2.2) := by rw [hrange]; exact he
    exact hmem

/-- Admissibility predicate for PQSB-Legacy (§6.2.2):
    - scalar positions `scIdx i` have depth `0`, pairwise distinct entries, and slot `i`
      draws from `⋃_{j ≤ i} I j` (`scalar_selection_fixed`),
    - auxiliary positions `auxIdx i r` have depth `L.auxDepth i`, entries in `L.auxPool`,
      and are **globally injective** across all `(i, r) : Σ i, Fin (L.t i)` (forcing each
      slot's subset `X i` to have card `L.t i` and forcing `X i` pairwise disjoint across slots!). -/
noncomputable def adm (n : Fin (k + L.numAux) → Sel N d) : Bool :=
  open Classical in
  decide (
    (∀ i : Fin k, (n (L.scIdx i)).2 = ⟨0, Nat.zero_lt_succ d⟩) ∧
    Function.Injective (fun i : Fin k => (n (L.scIdx i)).1) ∧
    (∀ i : Fin k, ∃ j : Fin k, j ≤ i ∧ (n (L.scIdx i)).1 ∈ L.I j) ∧
    (∀ i : Fin k, ∀ r : Fin (L.t i),
      (n (L.auxIdx i r)).2 = L.auxDepth i ∧ (n (L.auxIdx i r)).1 ∈ L.auxPool) ∧
    Function.Injective (fun p : Σ i : Fin k, Fin (L.t i) => (n (L.auxIdx p.1 p.2)).1))

/-- Base malleable `HashChain.scheme` (`d + 1`-link chains) with bucketed secrets. -/
noncomputable def baseScheme :
    Malleable.Scheme (In X V d) V ((Fin N → X) × (Fin N → V)) (Fin N → V)
      (Sel N d) (Val X V) (k + L.numAux) :=
  HashChain.scheme (bucketSecrets L.bucket) (fun _ _ _ => true) L.adm (Nat.add_pos_left L.hk L.numAux)

/-- Single-slot real search given prior pool usage state `u : L.PoolState i.val`. -/
noncomputable def slotStep (i : Fin k) (x : Fin N → X) (u : L.PoolState i.val)
    (c : L.SubSet i → C) : Option (L.SubSet i × Fin N) :=
  (firstFin fun s : Fin (L.m i) =>
    decide (∃ e ∈ L.I i, c ((L.availEquiv i u).symm s).val ∈ L.A i (x e))).bind fun s =>
    let S := ((L.availEquiv i u).symm s).val
    if h : ∃ e ∈ L.I i, c S ∈ L.A i (x e) then some (S, h.choose) else none

private theorem A_disj_of_inBuckets {x : Fin N → X} (hb : InBuckets L.bucket x)
    (i : Fin k) {e₁ e₂ : Fin N} (h1 : e₁ ∈ L.I i) (h2 : e₂ ∈ L.I i) (hne : e₁ ≠ e₂) :
    Disjoint (L.A i (x e₁)) (L.A i (x e₂)) := by
  obtain ⟨b₁, hb₁⟩ := hb e₁
  obtain ⟨b₂, hb₂⟩ := hb e₂
  rw [hb₁, hb₂]
  exact L.A_disj i e₁ b₁ e₂ b₂ h1 h2 hne

theorem slotStep_eq_some_iff {x : Fin N → X} (hb : InBuckets L.bucket x)
    (i : Fin k) (u : L.PoolState i.val) (c : L.SubSet i → C) (S : L.SubSet i) (e : Fin N) :
    L.slotStep i x u c = some (S, e) ↔
      ∃ hS : S ∈ L.availSet i u.val,
        e ∈ L.I i ∧ c S ∈ L.A i (x e) ∧
        ∀ s' : Fin (L.m i), s' < L.availEquiv i u ⟨S, hS⟩ →
          ∀ e' ∈ L.I i, c ((L.availEquiv i u).symm s').val ∉ L.A i (x e') := by
  unfold slotStep
  constructor
  · intro h
    cases hf : firstFin (fun s : Fin (L.m i) =>
        decide (∃ e' ∈ L.I i, c ((L.availEquiv i u).symm s).val ∈ L.A i (x e'))) with
    | none => simp [hf] at h
    | some s₀ =>
      simp only [hf, Option.bind_some] at h
      have hspec := (firstFin_eq_some_iff _ s₀).mp hf
      have hex : ∃ e' ∈ L.I i, c ((L.availEquiv i u).symm s₀).val ∈ L.A i (x e') :=
        of_decide_eq_true hspec.1
      simp only [hex, ↓reduceDIte] at h
      cases Option.some.inj h
      have hS : ((L.availEquiv i u).symm s₀).val ∈ L.availSet i u.val :=
        ((L.availEquiv i u).symm s₀).property
      refine ⟨hS, hex.choose_spec.1, hex.choose_spec.2, fun s' hs' e' he' hmem => ?_⟩
      have hs0_eq : L.availEquiv i u ⟨((L.availEquiv i u).symm s₀).val, hS⟩ = s₀ := by
        simp
      rw [hs0_eq] at hs'
      have hfalse := hspec.2 s' hs'
      simp only [decide_eq_false_iff_not, not_exists, not_and] at hfalse
      exact hfalse e' he' hmem
  · rintro ⟨hS, he, hcS, hprev⟩
    let s₀ : Fin (L.m i) := L.availEquiv i u ⟨S, hS⟩
    have hS_eq : ((L.availEquiv i u).symm s₀).val = S := by simp [s₀]
    have hf : firstFin (fun s : Fin (L.m i) =>
        decide (∃ e' ∈ L.I i, c ((L.availEquiv i u).symm s).val ∈ L.A i (x e'))) = some s₀ := by
      rw [firstFin_eq_some_iff]
      refine ⟨decide_eq_true ⟨e, he, by rw [hS_eq]; exact hcS⟩, fun s' hs' => ?_⟩
      simp only [decide_eq_false_iff_not, not_exists, not_and]
      exact hprev s' hs'
    simp only [hf, Option.bind_some, hS_eq]
    have hex : ∃ e' ∈ L.I i, c S ∈ L.A i (x e') := ⟨e, he, hcS⟩
    simp only [hex, ↓reduceDIte]
    have huniq : hex.choose = e := by
      by_contra hne
      exact Finset.disjoint_left.mp (L.A_disj_of_inBuckets hb i hex.choose_spec.1 he hne)
        hex.choose_spec.2 hcS
    rw [huniq]

theorem slotStep_isSome_iff {x : Fin N → X} (hb : InBuckets L.bucket x)
    (i : Fin k) (u : L.PoolState i.val) (c : L.SubSet i → C) :
    (L.slotStep i x u c).isSome ↔ ∃ S ∈ L.availSet i u.val, ∃ e ∈ L.I i, c S ∈ L.A i (x e) := by
  constructor
  · intro h
    obtain ⟨⟨S, e⟩, hSe⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hS, he, hcS, -⟩ := (L.slotStep_eq_some_iff hb i u c S e).mp hSe
    exact ⟨S, hS, e, he, hcS⟩
  · rintro ⟨S, hS, e, he, hcS⟩
    have hne : firstFin (fun s : Fin (L.m i) =>
        decide (∃ e' ∈ L.I i, c ((L.availEquiv i u).symm s).val ∈ L.A i (x e'))) ≠ none := by
      intro hnone
      let s := L.availEquiv i u ⟨S, hS⟩
      have := List.find?_eq_none.mp hnone s (List.mem_finRange s)
      simp only [s, Equiv.symm_apply_apply, decide_eq_true_eq, not_exists, not_and] at this
      exact this e he hcS
    obtain ⟨s₀, hs₀⟩ := Option.ne_none_iff_exists'.mp hne
    have hspec := (firstFin_eq_some_iff _ s₀).mp hs₀
    have hex : ∃ e' ∈ L.I i, c ((L.availEquiv i u).symm s₀).val ∈ L.A i (x e') :=
      of_decide_eq_true hspec.1
    rw [Option.isSome_iff_exists]
    refine ⟨(((L.availEquiv i u).symm s₀).val, hex.choose),
      (L.slotStep_eq_some_iff hb i u c _ hex.choose).mpr
        ⟨((L.availEquiv i u).symm s₀).property, hex.choose_spec.1, hex.choose_spec.2,
          fun s' hs' e' he' hmem => ?_⟩⟩
    have hs0_eq : L.availEquiv i u ⟨((L.availEquiv i u).symm s₀).val,
        ((L.availEquiv i u).symm s₀).property⟩ = s₀ := by simp
    rw [hs0_eq] at hs'
    have hfalse := hspec.2 s' hs'
    simp only [decide_eq_false_iff_not, not_exists, not_and] at hfalse
    exact hfalse e' he' hmem

/-- Advance pool usage state `u : L.PoolState i.val` by adding disjoint `S ∈ availSet i u.val`. -/
def nextPoolState (i : Fin k) (u : L.PoolState i.val) (S : L.SubSet i)
    (hS : S ∈ L.availSet i u.val) : L.PoolState (i.val + 1) :=
  ⟨u.val ∪ S.val,
    Finset.union_subset u.2.1 S.2.1,
    by
      have hdisj : Disjoint u.val S.val := ((Finset.mem_filter.mp hS).2).symm
      rw [Finset.card_union_of_disjoint hdisj, u.2.2, S.2.2, L.prefixSum_succ i]⟩

/-- Sequential multi-slot real search over slots `0, …, r - 1` (`r ≤ k`), passing the
    accumulated `PoolState r` so every chosen subset `X i` is disjoint from earlier `X j`. -/
noncomputable def runSlotsAux (x : Fin N → X) (w : L.Chal) :
    (r : ℕ) → r ≤ k → Option (L.PoolState r × (Fin k → Fin N) × (∀ i : Fin k, L.SubSet i))
  | 0, _ =>
    some (⟨∅, Finset.empty_subset _, by simp [prefixSum_zero]⟩,
      fun i => (L.I_nonempty i).choose, L.defaultSubSet)
  | r + 1, hr =>
    (runSlotsAux x w r (Nat.le_of_succ_le hr)).bind fun st =>
      let i : Fin k := ⟨r, hr⟩
      (L.slotStep i x st.1 (w.slot i)).bind fun res =>
        if hS : res.1 ∈ L.availSet i st.1.val then
          some (L.nextPoolState i st.1 res.1 hS,
            Function.update st.2.1 i res.2,
            fun j => if hj : j = i then hj ▸ res.1 else st.2.2 j)
        else none

theorem runSlotsAux_used_prefix (x : Fin N → X) (w : L.Chal) :
    ∀ (r : ℕ) (hr : r ≤ k) (u : L.PoolState r) (ℓ : Fin k → Fin N) (X : ∀ i : Fin k, L.SubSet i),
      L.runSlotsAux x w r hr = some (u, ℓ, X) →
      (∀ i₁ i₂ : Fin k, i₁.val < r → i₂.val < r → i₁ ≠ i₂ → Disjoint (X i₁).val (X i₂).val) ∧
      (u.val = (Finset.univ.filter fun j : Fin k => j.val < r).biUnion fun j => (X j).val) := by
  intro r
  induction r with
  | zero =>
    intro hr u ℓ X h
    simp only [runSlotsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, -, -⟩
    exact ⟨fun i₁ _ h1 => by omega, by simp⟩
  | succ r ih =>
    intro hr u ℓ X h
    unfold runSlotsAux at h
    cases hprev : L.runSlotsAux x w r (Nat.le_of_succ_le hr) with
    | none => simp [hprev] at h
    | some st =>
      simp only [hprev, Option.bind_some] at h
      cases hstep : L.slotStep ⟨r, hr⟩ x st.1 (w.slot ⟨r, hr⟩) with
      | none => simp [hstep] at h
      | some res =>
        simp only [hstep, Option.bind_some] at h
        split_ifs at h with hS
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hdisj_prev, hu_prev⟩ := ih (Nat.le_of_succ_le hr) st.1 st.2.1 st.2.2 hprev
        have hSdisj : Disjoint res.1.val st.1.val := (Finset.mem_filter.mp hS).2
        have hupd : ∀ j : Fin k, j.val < r →
            (if hj : j = ⟨r, hr⟩ then hj ▸ res.1 else st.2.2 j) = st.2.2 j := fun j hj => by
          have hne : j ≠ ⟨r, hr⟩ := fun h => by rw [h] at hj; dsimp at hj; omega
          simp [hne]
        constructor
        · intro i₁ i₂ h1 h2 hne
          by_cases he1 : i₁ = ⟨r, hr⟩
          · subst he1
            have h2lt : i₂.val < r := by
              have : i₂.val ≠ r := fun h => hne (Fin.ext h.symm)
              omega
            simp only [↓reduceDIte, hupd i₂ h2lt]
            refine Finset.disjoint_of_subset_right ?_ hSdisj
            rw [hu_prev]
            exact Finset.subset_biUnion_of_mem (fun j => (st.2.2 j).val) (by simp [h2lt])
          · by_cases he2 : i₂ = ⟨r, hr⟩
            · subst he2
              have h1lt : i₁.val < r := by
                have : i₁.val ≠ r := fun h => hne (Fin.ext h)
                omega
              simp only [↓reduceDIte, hupd i₁ h1lt]
              refine (Finset.disjoint_of_subset_right ?_ hSdisj).symm
              rw [hu_prev]
              exact Finset.subset_biUnion_of_mem (fun j => (st.2.2 j).val) (by simp [h1lt])
            · have h1lt : i₁.val < r := by
                have : i₁.val ≠ r := fun h => he1 (Fin.ext h)
                omega
              have h2lt : i₂.val < r := by
                have : i₂.val ≠ r := fun h => he2 (Fin.ext h)
                omega
              simp only [hupd i₁ h1lt, hupd i₂ h2lt]
              exact hdisj_prev i₁ i₂ h1lt h2lt hne
        · simp only [nextPoolState, hu_prev]
          ext e
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · rintro (⟨j, hj, hej⟩ | heS)
            · refine ⟨j, by omega, ?_⟩
              simpa [hupd j hj] using hej
            · exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, by simp [heS]⟩
          · rintro ⟨j, hj, hej⟩
            by_cases hjeq : j = ⟨r, hr⟩
            · subst hjeq
              simp only [↓reduceDIte] at hej
              exact Or.inr hej
            · have hjlt : j.val < r := by
                have : j.val ≠ r := fun h => hjeq (Fin.ext h)
                omega
              simp only [hupd j hjlt] at hej
              exact Or.inl ⟨j, hjlt, hej⟩

/-- Full multi-slot real search: runs all `k` slots sequentially over `L.auxPool`. -/
noncomputable def legacySearch (H : In X V d → V) (key : (Fin N → X) × (Fin N → V))
    (w : L.Chal) : Option L.Payload :=
  open Classical in
  if _hk : key.2 = commit H key.1 ∧ InBuckets L.bucket key.1 then
    (L.runSlotsAux key.1 w k le_rfl).map fun st =>
      let sel := L.combineSel st.2.1 st.2.2
      (sel, fun i => honestVal H key.1 (sel i).1 (sel i).2)
  else none

/-- Unrestricted puzzle check: extracts the revealed scalar secrets `x_i` from `g.2 (scIdx i)`
    and the opened auxiliary subsets `X_i = chosenSubset g.1 i`, and verifies
    `w.slot i ⟨X_i, ...⟩ ∈ L.A_adv i x_i` for every slot `i : Fin k`. -/
noncomputable def checkRaw (_p : Fin N → V) (w : L.Chal) (g : L.Payload) : Bool :=
  open Classical in
  decide (∀ i : Fin k,
    ∃ (hsub : L.chosenSubset g.1 i ⊆ L.auxPool) (hcard : (L.chosenSubset g.1 i).card = L.t i)
      (x : X),
      revealedSecret (g.2 (L.scIdx i)) = some x ∧
      w.slot i ⟨L.chosenSubset g.1 i, hsub, hcard⟩ ∈ L.A_adv i x)

/-- Duplicate-commitment-rejecting puzzle check (`Function.Injective p ∧ checkRaw`). -/
noncomputable def checkInj (p : Fin N → V) (w : L.Chal) (g : L.Payload) : Bool :=
  open Classical in
  decide (Function.Injective p) && L.checkRaw p w g

/-- Concrete PQSB-Legacy `Script.Construction` with duplicate-commitment check. -/
noncomputable def constructionInj :
    Construction (In X V d) V ((Fin N → X) × (Fin N → V)) (Fin N → V)
      (Sel N d) (Val X V) (k + L.numAux) L.Chal L.Payload where
  base := L.baseScheme
  search := L.legacySearch
  baseOf := id
  check := L.checkInj
  search_sign := by
    intro H key w g hg
    unfold legacySearch at hg
    split_ifs at hg with hk
    rcases Option.map_eq_some_iff.mp hg with ⟨st, -, rfl⟩
    rfl

/-- Concrete PQSB-Legacy `Script.Construction` without duplicate-commitment check. -/
noncomputable def constructionRaw :
    Construction (In X V d) V ((Fin N → X) × (Fin N → V)) (Fin N → V)
      (Sel N d) (Val X V) (k + L.numAux) L.Chal L.Payload where
  base := L.baseScheme
  search := L.legacySearch
  baseOf := id
  check := L.checkRaw
  search_sign := L.constructionInj.search_sign

theorem runSlotsAux_step_spec {x : Fin N → X} (hb : InBuckets L.bucket x) (w : L.Chal) :
    ∀ (r : ℕ) (hr : r ≤ k) (u : L.PoolState r) (ℓ : Fin k → Fin N) (X : ∀ i : Fin k, L.SubSet i),
      L.runSlotsAux x w r hr = some (u, ℓ, X) →
      ∀ i : Fin k, i.val < r → ℓ i ∈ L.I i ∧ w.slot i (X i) ∈ L.A i (x (ℓ i)) := by
  intro r
  induction r with
  | zero => intro _ _ _ _ _ i hi; omega
  | succ r ih =>
    intro hr u ℓ X h i hi
    unfold runSlotsAux at h
    cases hprev : L.runSlotsAux x w r (Nat.le_of_succ_le hr) with
    | none => simp [hprev] at h
    | some st =>
      simp only [hprev, Option.bind_some] at h
      cases hstep : L.slotStep ⟨r, hr⟩ x st.1 (w.slot ⟨r, hr⟩) with
      | none => simp [hstep] at h
      | some res =>
        simp only [hstep, Option.bind_some] at h
        split_ifs at h with hS
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        by_cases heq : i = ⟨r, hr⟩
        · subst heq
          obtain ⟨-, he, hcS, -⟩ := (L.slotStep_eq_some_iff hb ⟨r, hr⟩ st.1 _ _ _).mp hstep
          simp [he, hcS]
        · have hilt : i.val < r := by
            have : i.val ≠ r := fun h => heq (Fin.ext h)
            omega
          simp only [Function.update_of_ne heq, heq, ↓reduceDIte]
          exact ih (Nat.le_of_succ_le hr) st.1 st.2.1 st.2.2 hprev i hilt

/-- Completeness: whenever `A i x ⊆ A_adv i x`, every payload found by `legacySearch`
    passes full `constructionRaw.verify` (including `adm`, hash-chain verification, and `checkRaw`). -/
theorem honest_verifies {Msg Nonce : Type}
    (hsub : ∀ i x, L.A i x ⊆ L.A_adv i x)
    (H : In X V d → V) (chal : Msg × Nonce → L.Chal) (key : (Fin N → X) × (Fin N → V))
    (m : Msg) (ρ : Nonce) (g : L.Payload)
    (hg : L.legacySearch H key (chal (m, ρ)) = some g) :
    L.constructionRaw.verify H chal (L.baseScheme.pk key) m ρ g = true := by
  classical
  unfold legacySearch at hg
  split_ifs at hg with hk
  rcases Option.map_eq_some_iff.mp hg with ⟨⟨u, ℓ, X⟩, hrun, rfl⟩
  have hspec := L.runSlotsAux_step_spec hk.2 (chal (m, ρ)) k le_rfl u ℓ X hrun
  have hdisj := (L.runSlotsAux_used_prefix key.1 (chal (m, ρ)) k le_rfl u ℓ X hrun).1
  unfold Construction.verify constructionRaw
  simp only [id_eq, Bool.and_eq_true]
  constructor
  · rw [baseScheme, HashChain.pk_eq, hk.1, HashChain.verify_iff]
    refine ⟨?_, fun i => ?_⟩
    · unfold adm
      simp only [decide_eq_true_eq]
      refine ⟨fun i => by simp [combineSel_scIdx], ?_, ?_, ?_, ?_⟩
      · intro i₁ i₂ heq
        simp only [combineSel_scIdx] at heq
        by_contra hne
        exact Finset.disjoint_left.mp (L.I_disj i₁ i₂ hne) (hspec i₁ i₁.isLt).1
          (heq ▸ (hspec i₂ i₂.isLt).1)
      · intro i
        exact ⟨i, le_rfl, by simp [combineSel_scIdx, (hspec i i.isLt).1]⟩
      · intro i r
        rw [L.combineSel_auxIdx]
        exact ⟨rfl, (X i).2.1 (Finset.orderEmbOfFin_mem (X i).val (X i).2.2 r)⟩
      · rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq
        simp only [combineSel_auxIdx] at heq
        have hi : i₁ = i₂ := by
          by_contra hne
          have h1 := Finset.orderEmbOfFin_mem (X i₁).val (X i₁).2.2 r₁
          have h2 := Finset.orderEmbOfFin_mem (X i₂).val (X i₂).2.2 r₂
          exact Finset.disjoint_left.mp (hdisj i₁ i₂ i₁.isLt i₂.isLt hne) h1 (heq ▸ h2)
        subst hi
        have hr : r₁ = r₂ := ((X i₁).val.orderEmbOfFin (X i₁).2.2).injective heq
        subst hr
        rfl
    · unfold checkOpening
      rw [toIn_honestVal]
      simp only [evalIn_honestIn, decide_true]
  · unfold checkRaw
    simp only [decide_eq_true_eq]
    intro i
    have hch := L.chosenSubset_combineSel ℓ X i
    refine ⟨hch ▸ (X i).2.1, hch ▸ (X i).2.2, key.1 (ℓ i), ?_, ?_⟩
    · rw [L.combineSel_scIdx]; rfl
    · have hsubEq : (⟨L.chosenSubset (L.combineSel ℓ X) i, hch ▸ (X i).2.1, hch ▸ (X i).2.2⟩ :
          L.SubSet i) = X i := Subtype.ext hch
      rw [hsubEq]
      exact hsub i _ (hspec i i.isLt).2

/-! ### Per-slot cardinalities, `theta`, `gamma`, `alpha`, and sequential `SimSubset` simulator -/

/-- Set of slot-`i` challenge functions `SubSet i → C` accepted by scalar `x` on `availSet i u`. -/
def singleAcceptSet (i : Fin k) (x : X) (u : L.PoolState i.val) : Finset (L.SubSet i → C) :=
  Finset.univ.filter fun c => ∃ S ∈ L.availSet i u.val, c S ∈ L.A i x

/-- Constant cardinality of `singleAcceptSet i x u` (independent of both `x` and `u`!):
    `(|C|^{m i} - (|C| - a i)^{m i}) * |C|^{M i - m i}`. -/
def singleAcceptCard (i : Fin k) : ℕ :=
  (Fintype.card C ^ L.m i - (Fintype.card C - L.a i) ^ L.m i) *
    Fintype.card C ^ (L.M i - L.m i)

theorem card_singleAcceptSet (i : Fin k) (x : X) (u : L.PoolState i.val) :
    (L.singleAcceptSet i x u).card = L.singleAcceptCard i := by
  unfold singleAcceptSet singleAcceptCard
  rw [card_exists_mem_on_subset, L.card_availSet i u, L.A_card i x]

/-- Constant cardinality of succeeding slot-`i` challenge functions (independent of `x` and `u`):
    `(|C|^{m i} - (|C| - |I i| a i)^{m i}) * |C|^{M i - m i}`. -/
def slotSuccessCard (i : Fin k) : ℕ :=
  (Fintype.card C ^ L.m i - (Fintype.card C - (L.I i).card * L.a i) ^ L.m i) *
    Fintype.card C ^ (L.M i - L.m i)

theorem card_biUnion_A {x : Fin N → X} (hb : InBuckets L.bucket x) (i : Fin k) :
    ((L.I i).biUnion fun e => L.A i (x e)).card = (L.I i).card * L.a i := by
  rw [Finset.card_biUnion fun e₁ h1 e₂ h2 hne => L.A_disj_of_inBuckets hb i h1 h2 hne]
  rw [Finset.sum_congr rfl fun e _ => L.A_card i (x e)]
  simp

theorem card_slotStep_isSome {x : Fin N → X} (hb : InBuckets L.bucket x)
    (i : Fin k) (u : L.PoolState i.val) :
    (Finset.univ.filter fun c : L.SubSet i → C => (L.slotStep i x u c).isSome = true).card =
      L.slotSuccessCard i := by
  have hset : (Finset.univ.filter fun c : L.SubSet i → C => (L.slotStep i x u c).isSome = true) =
      Finset.univ.filter fun c : L.SubSet i → C =>
        ∃ S ∈ L.availSet i u.val, c S ∈ (L.I i).biUnion fun e => L.A i (x e) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      L.slotStep_isSome_iff hb]
  rw [hset, card_exists_mem_on_subset, L.card_availSet i u, L.card_biUnion_A hb]
  rfl

private theorem singleAcceptCard_pos (i : Fin k) : 0 < L.singleAcceptCard i := by
  unfold singleAcceptCard
  have hle : L.a i ≤ Fintype.card C := by
    rw [← L.A_card i L.defaultX]; exact Finset.card_le_univ _
  have hlt : Fintype.card C - L.a i < Fintype.card C :=
    Nat.sub_lt (lt_of_lt_of_le (L.a_pos i) hle) (L.a_pos i)
  exact Nat.mul_pos (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hlt (L.m_pos i).ne'))
    (Nat.pow_pos (Fintype.card_pos (α := C)))

private theorem slotSuccessCard_pos (i : Fin k) : 0 < L.slotSuccessCard i := by
  unfold slotSuccessCard
  let x₀ : Fin N → X := fun e => L.bucket e (Classical.arbitrary B)
  have hb₀ : InBuckets L.bucket x₀ := fun e => ⟨Classical.arbitrary B, rfl⟩
  have hle : (L.I i).card * L.a i ≤ Fintype.card C := by
    rw [← L.card_biUnion_A hb₀]; exact Finset.card_le_univ _
  have hpos : 0 < (L.I i).card * L.a i := Nat.mul_pos (L.I_nonempty i).card_pos (L.a_pos i)
  have hlt : Fintype.card C - (L.I i).card * L.a i < Fintype.card C :=
    Nat.sub_lt (lt_of_lt_of_le hpos hle) hpos
  exact Nat.mul_pos (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hlt (L.m_pos i).ne'))
    (Nat.pow_pos (Fintype.card_pos (α := C)))

/-- Per-slot success probability `θ_i = (|C|^{m_i} - (|C| - |I_i| a_i)^{m_i}) / |C|^{m_i}`. -/
noncomputable def thetaSlot (i : Fin k) : ℝ≥0∞ :=
  ((Fintype.card C ^ L.m i - (Fintype.card C - (L.I i).card * L.a i) ^ L.m i : ℕ) : ℝ≥0∞) /
    ((Fintype.card C ^ L.m i : ℕ) : ℝ≥0∞)

/-- Total per-round success probability `θ = ∏ i, θ_i`. -/
noncomputable def theta : ℝ≥0∞ := ∏ i : Fin k, L.thetaSlot i

/-- Per-slot simulation loss `Γ_i = |I_i| · (|C|^{m_i} - (|C| - a_i)^{m_i}) / (|C|^{m_i} - (|C| - |I_i| a_i)^{m_i})`. -/
noncomputable def gammaSlot (i : Fin k) : ℝ≥0∞ :=
  (((L.I i).card * (Fintype.card C ^ L.m i - (Fintype.card C - L.a i) ^ L.m i) : ℕ) : ℝ≥0∞) /
    ((Fintype.card C ^ L.m i - (Fintype.card C - (L.I i).card * L.a i) ^ L.m i : ℕ) : ℝ≥0∞)

/-- Total multi-slot simulation loss `Γ = ∏ i, Γ_i` (Proposition 3 slot-factor multiplication). -/
noncomputable def gamma : ℝ≥0∞ := ∏ i : Fin k, L.gammaSlot i

/-- Forger bound `α = ∏ i, a_adv i / |C|` (`μ = 1`, zero assignment factor, zero subset factor). -/
noncomputable def alpha : ℝ≥0∞ :=
  ∏ i : Fin k, (L.a_adv i : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞)

/-- Product of per-slot scalar-set sizes `∏ i, |I i|`. -/
def prodICard : ℕ := ∏ i : Fin k, (L.I i).card

theorem prodICard_pos : 0 < L.prodICard :=
  Finset.prod_pos fun i _ => (L.I_nonempty i).card_pos

/-- Product of per-slot `singleAcceptCard i` across all `k` slots. -/
def prodSingleAccept : ℕ := ∏ i : Fin k, L.singleAcceptCard i

theorem prodSingleAccept_pos : 0 < L.prodSingleAccept :=
  Finset.prod_pos fun i _ => L.singleAcceptCard_pos i

private noncomputable def eEquiv :
    {ℓ : Fin k → Fin N // ℓ ∈ Fintype.piFinset L.I} ≃ Fin L.prodICard :=
  (Fintype.piFinset L.I).equivFinOfCardEq (by rw [Fintype.card_piFinset]; rfl)

private noncomputable def cTupleEquiv :
    (∀ i : Fin k, Fin (L.singleAcceptCard i)) ≃ Fin L.prodSingleAccept :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_pi]; simp [prodSingleAccept])

private noncomputable def singleAcceptEquiv (i : Fin k) (x : X) (u : L.PoolState i.val) :
    {c : L.SubSet i → C // c ∈ L.singleAcceptSet i x u} ≃ Fin (L.singleAcceptCard i) :=
  (L.singleAcceptSet i x u).equivFinOfCardEq (L.card_singleAcceptSet i x u)

/-- Sequential simulator slot reconstruction over slots `0, …, r - 1`:
    given opened scalar secrets `xs : Fin k → X` and uniform coin tuple `cs`, reconstructs the
    disjoint auxiliary subsets `X i` and challenge functions `w.slot i` sequentially. -/
noncomputable def simSlotsAux (xs : Fin k → X) (cs : ∀ i : Fin k, Fin (L.singleAcceptCard i)) :
    (r : ℕ) → r ≤ k →
    L.PoolState r × (∀ i : Fin k, L.SubSet i) × (∀ i : Fin k, L.SubSet i → C)
  | 0, _ =>
    (⟨∅, Finset.empty_subset _, by simp [prefixSum_zero]⟩,
      L.defaultSubSet, fun _ _ => Classical.arbitrary C)
  | r + 1, hr =>
    let prev := simSlotsAux xs cs r (Nat.le_of_succ_le hr)
    let i : Fin k := ⟨r, hr⟩
    let cSub := (L.singleAcceptEquiv i (xs i) prev.1).symm (cs i)
    let c : L.SubSet i → C := cSub.val
    have hcMem : ∃ S ∈ L.availSet i prev.1.val, c S ∈ L.A i (xs i) :=
      (Finset.mem_filter.mp cSub.property).2
    have hne : firstFin (fun s : Fin (L.m i) =>
        decide (c ((L.availEquiv i prev.1).symm s).val ∈ L.A i (xs i))) ≠ none := by
      intro hnone
      obtain ⟨S, hS, hcS⟩ := hcMem
      let s := L.availEquiv i prev.1 ⟨S, hS⟩
      have := List.find?_eq_none.mp hnone s (List.mem_finRange s)
      simp [s, hcS] at this
    let s₀ := (firstFin (fun s : Fin (L.m i) =>
        decide (c ((L.availEquiv i prev.1).symm s).val ∈ L.A i (xs i)))).get
        (Option.isSome_iff_ne_none.mpr hne)
    let S₀ := ((L.availEquiv i prev.1).symm s₀).val
    have hS₀ : S₀ ∈ L.availSet i prev.1.val := ((L.availEquiv i prev.1).symm s₀).property
    (L.nextPoolState i prev.1 S₀ hS₀,
     fun j => if hj : j = i then hj ▸ S₀ else prev.2.1 j,
     fun j => if hj : j = i then hj ▸ c else prev.2.2 j)

/-- Exact two-phase `SimSubset` multi-slot simulator (`Qs = 0` queries to `H`, `Γ = ∏ i, Γ_i`):
    1. Draws `ℓ i ∈ I i` uniformly and per-slot coins `cs i : Fin (singleAcceptCard i)` uniformly.
    2. Requests the `k` scalar openings FIRST via `requestSplit`, extracts the opened root secrets
       `xs i` from `sigs_sc`, runs `simSlotsAux xs cs k le_rfl` to compute `(X, w)`.
    3. Requests all `∑ i, t i` auxiliary openings for `X` at depths `auxDepth i`, and outputs
       `((sel, sigs), w)`. -/
noncomputable def simulator :
    Simulator (In X V d) V (Fin N → V) (Sel N d) (Val X V) (k + L.numAux) L.Payload L.Chal :=
  have : NeZero L.prodICard := ⟨L.prodICard_pos.ne'⟩
  have : NeZero L.prodSingleAccept := ⟨L.prodSingleAccept_pos.ne'⟩
  fun _p => do
    let eIdx ← $ᵗ Fin L.prodICard
    let cIdx ← $ᵗ Fin L.prodSingleAccept
    let ℓ : Fin k → Fin N := (L.eEquiv.symm eIdx).val
    let cs : ∀ i : Fin k, Fin (L.singleAcceptCard i) := L.cTupleEquiv.symm cIdx
    let sel1 : Fin k → Sel N d := fun i => (ℓ i, ⟨0, Nat.zero_lt_succ d⟩)
    let mkState (sigs1 : Fin k → Val X V) :=
      let xs : Fin k → X := fun i => (revealedSecret (sigs1 i)).getD L.defaultX
      L.simSlotsAux xs cs k le_rfl
    return requestSplit sel1
      (fun sigs1 => L.auxSel (mkState sigs1).2.1)
      (fun sigs1 sigs2 =>
        let st := mkState sigs1
        ((L.combineSel ℓ st.2.1, Fin.addCases sigs1 sigs2), ⟨st.2.2⟩))

theorem simulator_within_zero :
    ∀ p, ∀ s ∈ support (L.simulator p), s.Within 0 := by
  intro p s hs
  unfold simulator at hs
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hs
  obtain ⟨_, -, _, -, rfl⟩ := hs
  exact requestSplit_within _ _ _

theorem theta_pos : 0 < L.theta := by
  unfold theta
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt ?_)
  unfold thetaSlot
  have hpos : 0 < Fintype.card C ^ L.m i - (Fintype.card C - (L.I i).card * L.a i) ^ L.m i := by
    have h := L.slotSuccessCard_pos i
    unfold slotSuccessCard at h
    exact (Nat.mul_pos_iff_of_pos_right (Nat.pow_pos (Fintype.card_pos (α := C)))).mp h
  exact ENNReal.div_pos (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

/-- Inductive counting lemma: the number of challenge tuples `w : L.Chal` on which the first
    `r` slots succeed is `(∏_{j < r} slotSuccessCard j) * (∏_{j ≥ r} |C|^{M j})`. -/
private theorem card_runSlotsAux_isSome {x : Fin N → X} (hb : InBuckets L.bucket x) :
    ∀ (r : ℕ) (hr : r ≤ k),
      (Finset.univ.filter fun w : L.Chal => (L.runSlotsAux x w r hr).isSome = true).card =
        (∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r), L.slotSuccessCard j) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin k => r ≤ j.val), Fintype.card C ^ L.M j) := by
  intro r
  induction r with
  | zero =>
    intro hr
    have hall : (Finset.univ.filter fun w : L.Chal => (L.runSlotsAux x w 0 hr).isSome = true) =
        Finset.univ := by ext w; simp [runSlotsAux]
    have hlt : (Finset.univ.filter fun j : Fin k => j.val < 0) = ∅ := by ext j; simp
    have hge : (Finset.univ.filter fun j : Fin k => 0 ≤ j.val) = Finset.univ := by ext j; simp
    rw [hall, hlt, hge, Finset.prod_empty, one_mul, Finset.card_univ, card_legacyChal]
  | succ r ih =>
    intro hr
    let i : Fin k := ⟨r, hr⟩
    -- Note that `runSlotsAux x w r` does NOT depend on `w.slot i`!
    have hdep : ∀ (n : ℕ) (hn : n ≤ k) (w₁ w₂ : L.Chal),
        (∀ j : Fin k, j.val < n → w₁.slot j = w₂.slot j) →
        L.runSlotsAux x w₁ n hn = L.runSlotsAux x w₂ n hn := by
      intro n
      induction n with
      | zero => intros; rfl
      | succ n' ih' =>
        intro hn w₁ w₂ heq
        unfold runSlotsAux
        dsimp only
        rw [ih' (Nat.le_of_succ_le hn) w₁ w₂ (fun j hj => heq j (by omega)),
          heq ⟨n', hn⟩ (Nat.lt_succ_self n')]
    -- Partition `L.Chal` into `(w_without_i, w_i)` via `Equiv`:
    let splitChal : L.Chal ≃ ((∀ j : {j : Fin k // j ≠ i}, L.SubSet j.val → C) × (L.SubSet i → C)) :=
      { toFun := fun w => (fun j => w.slot j.val, w.slot i)
        invFun := fun p => ⟨fun j => if hj : j = i then hj ▸ p.2 else p.1 ⟨j, hj⟩⟩
        left_inv := fun w => by
          ext j S
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        right_inv := fun p => by
          refine Prod.ext ?_ ?_
          · funext ⟨j, hj⟩
            simp [hj]
          · simp }
    let liftBase (b : ∀ j : {j : Fin k // j ≠ i}, L.SubSet j.val → C) (c : L.SubSet i → C) : L.Chal :=
      splitChal.symm (b, c)
    have hprev_indep : ∀ b c₁ c₂,
        L.runSlotsAux x (liftBase b c₁) r (Nat.le_of_succ_le hr) =
          L.runSlotsAux x (liftBase b c₂) r (Nat.le_of_succ_le hr) := fun b c₁ c₂ =>
      hdep r (Nat.le_of_succ_le hr) _ _ fun j hj => by
        have hne : j ≠ i := fun h => by subst h; simp [i] at hj
        simp [liftBase, splitChal, hne]
    let c₀ : L.SubSet i → C := fun _ => Classical.arbitrary C
    let baseGood : Finset (∀ j : {j : Fin k // j ≠ i}, L.SubSet j.val → C) :=
      Finset.univ.filter fun b => (L.runSlotsAux x (liftBase b c₀) r (Nat.le_of_succ_le hr)).isSome = true
    have hbase_card : baseGood.card * Fintype.card C ^ L.M i =
        (Finset.univ.filter fun w : L.Chal =>
          (L.runSlotsAux x w r (Nat.le_of_succ_le hr)).isSome = true).card := by
      have hbij : (Finset.univ.filter fun w : L.Chal =>
            (L.runSlotsAux x w r (Nat.le_of_succ_le hr)).isSome = true).card =
          (baseGood ×ˢ (Finset.univ : Finset (L.SubSet i → C))).card := by
        refine Finset.card_nbij splitChal ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_product, and_true, baseGood] at hw ⊢
          have hEq : liftBase (splitChal w).1 (splitChal w).2 = w := splitChal.symm_apply_apply w
          rw [hprev_indep (splitChal w).1 c₀ (splitChal w).2, hEq]
          exact hw
        · intro w₁ _ w₂ _ h; exact splitChal.injective h
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true,
            baseGood, Finset.mem_filter, true_and] at hp
          refine ⟨splitChal.symm p, ?_, splitChal.apply_symm_apply p⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hprev_indep p.1 c₀ p.2]
          exact hp
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun]
    have hsucc_card :
        (Finset.univ.filter fun w : L.Chal => (L.runSlotsAux x w (r + 1) hr).isSome = true).card =
        baseGood.card * L.slotSuccessCard i := by
      let fiber (b : ∀ j : {j : Fin k // j ≠ i}, L.SubSet j.val → C) : Finset (L.SubSet i → C) :=
        Finset.univ.filter fun c => (L.runSlotsAux x (liftBase b c) (r + 1) hr).isSome = true
      have hfib_card : ∀ b ∈ baseGood, (fiber b).card = L.slotSuccessCard i := by
        intro b hbGood
        have hsome : (L.runSlotsAux x (liftBase b c₀) r (Nat.le_of_succ_le hr)).isSome = true :=
          (Finset.mem_filter.mp hbGood).2
        obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hsome
        have hfib_eq : fiber b =
            Finset.univ.filter fun c : L.SubSet i → C => (L.slotStep i x st.1 c).isSome = true := by
          ext c
          simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
          unfold runSlotsAux
          rw [hprev_indep b c c₀, hst, Option.bind_some]
          dsimp only
          have hslot : (liftBase b c).slot i = c := by simp [liftBase, splitChal]
          rw [hslot]
          cases hst' : L.slotStep i x st.1 c with
          | none => simp
          | some res =>
            have hS : res.1 ∈ L.availSet i st.1.val :=
              ((L.slotStep_eq_some_iff hb i st.1 c res.1 res.2).mp hst').1
            simp
            exact hS
        rw [hfib_eq, L.card_slotStep_isSome hb i st.1]
      have hbij : (Finset.univ.filter fun w : L.Chal =>
            (L.runSlotsAux x w (r + 1) hr).isSome = true).card =
          (baseGood.sigma fiber).card := by
        refine Finset.card_nbij (fun w => ⟨(splitChal w).1, (splitChal w).2⟩) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sigma, baseGood, fiber] at hw ⊢
          have hEq : liftBase (splitChal w).1 (splitChal w).2 = w := splitChal.symm_apply_apply w
          constructor
          · rw [hprev_indep (splitChal w).1 c₀ (splitChal w).2, hEq]
            unfold runSlotsAux at hw
            cases hr' : L.runSlotsAux x w r (Nat.le_of_succ_le hr) with
            | none => simp [hr'] at hw
            | some _ => simp
          · simpa [hEq] using hw
        · intro w₁ _ w₂ _ h
          have hp : splitChal w₁ = splitChal w₂ :=
            Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
          exact splitChal.injective hp
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_sigma, fiber, Finset.mem_filter,
            Finset.mem_univ, true_and] at hp
          refine ⟨liftBase p.1 p.2, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hp.2
          · simp [liftBase]
      rw [hbij, Finset.card_sigma, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul]
    -- Combine `hbase_card`, `ih`, and `hsucc_card`:
    have hsplit_ge : (Finset.univ.filter fun j : Fin k => r ≤ j.val) =
        insert i (Finset.univ.filter fun j : Fin k => r + 1 ≤ j.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        by_cases hjeq : j = i
        · exact Or.inl hjeq
        · right
          have : j.val ≠ r := fun he => hjeq (Fin.ext he)
          omega
      · rintro (rfl | h)
        · simp [i]
        · omega
    have hnotmem_ge : i ∉ Finset.univ.filter (fun j : Fin k => r + 1 ≤ j.val) := by
      simp [i]
    have hsplit_lt : (Finset.univ.filter fun j : Fin k => j.val < r + 1) =
        insert i (Finset.univ.filter fun j : Fin k => j.val < r) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        by_cases hjeq : j = i
        · exact Or.inl hjeq
        · right
          have : j.val ≠ r := fun he => hjeq (Fin.ext he)
          omega
      · rintro (rfl | h)
        · simp [i]
        · omega
    have hnotmem_lt : i ∉ Finset.univ.filter (fun j : Fin k => j.val < r) := by
      simp [i]
    have hbase_eq : baseGood.card =
        (∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r), L.slotSuccessCard j) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin k => r + 1 ≤ j.val), Fintype.card C ^ L.M j) := by
      have h1 := hbase_card.trans (ih (Nat.le_of_succ_le hr))
      rw [hsplit_ge, Finset.prod_insert hnotmem_ge] at h1
      have hpos : 0 < Fintype.card C ^ L.M i := Nat.pow_pos (Fintype.card_pos (α := C))
      have h1' : baseGood.card * Fintype.card C ^ L.M i =
          ((∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r), L.slotSuccessCard j) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin k => r + 1 ≤ j.val), Fintype.card C ^ L.M j)) *
            Fintype.card C ^ L.M i := by
        calc baseGood.card * Fintype.card C ^ L.M i
            = (∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r), L.slotSuccessCard j) *
                (Fintype.card C ^ L.M i *
                  ∏ j ∈ Finset.univ.filter (fun j : Fin k => r + 1 ≤ j.val),
                    Fintype.card C ^ L.M j) := h1
          _ = _ := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos h1'
    rw [hsucc_card, hbase_eq, hsplit_lt, Finset.prod_insert hnotmem_lt]
    ring

theorem round_success_eq (H : In X V d → V) (key : (Fin N → X) × (Fin N → V))
    (hk : key.2 = commit H key.1) (hb : InBuckets L.bucket key.1) :
    Pr{let w ← $ᵗ L.Chal}[(L.constructionInj.search H key w).isSome] = L.theta := by
  classical
  change Pr{let w ← $ᵗ L.Chal}[(L.legacySearch H key w).isSome] = L.theta
  rw [prEvent_uniformSample_eq_card_div, card_legacyChal]
  have hf : (Finset.univ.filter fun w : L.Chal => (L.legacySearch H key w).isSome = true) =
      Finset.univ.filter fun w : L.Chal => (L.runSlotsAux key.1 w k le_rfl).isSome = true := by
    ext w
    simp [legacySearch, hk, hb]
  rw [hf, L.card_runSlotsAux_isSome hb k le_rfl]
  have hlt : (Finset.univ.filter fun j : Fin k => j.val < k) = Finset.univ := by
    ext j; simp
  have hge : (Finset.univ.filter fun j : Fin k => k ≤ j.val) = ∅ := by
    ext j; simp [Nat.not_le.mpr j.isLt]
  rw [hlt, hge, Finset.prod_empty, mul_one]
  unfold theta thetaSlot slotSuccessCard
  rw [Nat.cast_prod, Nat.cast_prod,
    ← ENNReal.prod_div_distrib (fun _ _ _ _ _ => Or.inr (ENNReal.natCast_ne_top _))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hle := L.m_le_M_uncond i
  have hpow : Fintype.card C ^ L.M i =
      Fintype.card C ^ L.m i * Fintype.card C ^ (L.M i - L.m i) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow, Nat.cast_mul, Nat.cast_mul]
  have hne0 : ((Fintype.card C ^ (L.M i - L.m i) : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pow_pos (Fintype.card_pos (α := C))).ne'
  have hnetop : ((Fintype.card C ^ (L.M i - L.m i) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  exact ENNReal.mul_div_mul_right _ _ hne0 hnetop

theorem round_success_ge :
    ∀ H, ∀ key ∈ support (L.constructionInj.base.keygen H),
      L.theta ≤ Pr{let w ← $ᵗ L.Chal}[(L.constructionInj.search H key w).isSome] := by
  intro H key hkey
  change key ∈ support (do let x ← bucketSecrets L.bucket; return (x, commit H x)) at hkey
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hkey
  obtain ⟨x, hx, rfl⟩ := hkey
  exact (L.round_success_eq H (x, commit H x) rfl (bucketSecrets_inBuckets L.bucket x hx)).ge

/-- Encoding a successful real challenge `w` into simulator coins `cs` is left-inverted by
    `simSlotsAux`: running `simSlotsAux` on the encoded coins recovers the exact same pool
    states, auxiliary subsets `X`, and challenge functions `w.slot`! -/
private theorem simSlotsAux_recovers {x : Fin N → X} (hb : InBuckets L.bucket x)
    (w : L.Chal) (ℓ : Fin k → Fin N) (X : ∀ i : Fin k, L.SubSet i)
    (uK : L.PoolState k) (hrun : L.runSlotsAux x w k le_rfl = some (uK, ℓ, X)) :
    ∃ cs : ∀ i : Fin k, Fin (L.singleAcceptCard i),
      let simRes := L.simSlotsAux (fun i => x (ℓ i)) cs k le_rfl
      simRes.2.1 = X ∧ simRes.2.2 = w.slot := by
  -- Prove stronger inductive statement for every prefix `r ≤ k`:
  have hpref : ∀ (r : ℕ) (hr : r ≤ k),
      ∃ u : L.PoolState r, ∃ ℓr : Fin k → Fin N, ∃ Xr : ∀ i : Fin k, L.SubSet i,
        L.runSlotsAux x w r hr = some (u, ℓr, Xr) ∧
        (∀ j : Fin k, j.val < r → ℓr j = ℓ j ∧ Xr j = X j) := by
    intro r hr
    -- Show by downward induction from `k` to `r` that prefix `runSlotsAux` is `some` and agrees on `< r`:
    have hdown : ∀ (n : ℕ) (hn : n ≤ k),
        ∀ (un : L.PoolState n) (ℓn : Fin k → Fin N) (Xn : ∀ i : Fin k, L.SubSet i),
          L.runSlotsAux x w n hn = some (un, ℓn, Xn) →
          ∀ (r : ℕ) (hrn : r ≤ n),
            ∃ u : L.PoolState r, ∃ ℓr : Fin k → Fin N, ∃ Xr : ∀ i : Fin k, L.SubSet i,
              L.runSlotsAux x w r (le_trans hrn hn) = some (u, ℓr, Xr) ∧
              (∀ j : Fin k, j.val < r → ℓr j = ℓn j ∧ Xr j = Xn j) := by
      intro n
      induction n with
      | zero =>
        intro hn un ℓn Xn h r hrn
        have hr0 : r = 0 := by omega
        subst hr0
        exact ⟨un, ℓn, Xn, h, fun _ hj => by omega⟩
      | succ n ih =>
        intro hn un ℓn Xn h r hrn
        rcases eq_or_lt_of_le hrn with rfl | hlt
        · exact ⟨un, ℓn, Xn, h, fun _ _ => ⟨rfl, rfl⟩⟩
        · unfold runSlotsAux at h
          cases hprev : L.runSlotsAux x w n (Nat.le_of_succ_le hn) with
          | none => simp [hprev] at h
          | some st =>
            simp only [hprev, Option.bind_some] at h
            cases hstep : L.slotStep ⟨n, hn⟩ x st.1 (w.slot ⟨n, hn⟩) with
            | none => simp [hstep] at h
            | some res =>
              simp only [hstep, Option.bind_some] at h
              split_ifs at h with hS
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              obtain ⟨u, ℓr, Xr, hru, hagree⟩ := ih (Nat.le_of_succ_le hn) st.1 st.2.1 st.2.2 hprev r (by omega)
              refine ⟨u, ℓr, Xr, hru, fun j hj => ?_⟩
              have hne : j ≠ ⟨n, hn⟩ := fun he => by rw [he] at hj; dsimp at hj; omega
              obtain ⟨h1, h2⟩ := hagree j hj
              simp [hne, h1, h2]
    exact hdown k le_rfl uK ℓ X hrun r hr
  -- For each slot `i`, extract the unique state `u_i` at step `i` and encode `w.slot i`:
  let stOf (i : Fin k) : L.PoolState i.val := (hpref i.val (Nat.le_of_lt i.isLt)).choose
  have hstSpec (i : Fin k) :
      ∃ ℓr Xr, L.runSlotsAux x w i.val (Nat.le_of_lt i.isLt) = some (stOf i, ℓr, Xr) ∧
        ∀ j : Fin k, j.val < i.val → ℓr j = ℓ j ∧ Xr j = X j :=
    (hpref i.val (Nat.le_of_lt i.isLt)).choose_spec
  have hstep_i (i : Fin k) :
      L.slotStep i x (stOf i) (w.slot i) = some (X i, ℓ i) := by
    obtain ⟨u', ℓ', X', hrun', hagree'⟩ := hpref (i.val + 1) i.isLt
    unfold runSlotsAux at hrun'
    obtain ⟨ℓr, Xr, hru, -⟩ := hstSpec i
    rw [hru, Option.bind_some] at hrun'
    cases hst : L.slotStep i x (stOf i) (w.slot i) with
    | none => simp [hst] at hrun'
    | some res =>
      simp only [hst, Option.bind_some] at hrun'
      split_ifs at hrun' with hS
      simp only [Option.some.injEq, Prod.mk.injEq] at hrun'
      obtain ⟨-, rfl, rfl⟩ := hrun'
      obtain ⟨hℓi, hXi⟩ := hagree' i (Nat.lt_succ_self i.val)
      simp only [Function.update_self, ↓reduceDIte] at hℓi hXi
      rw [← hℓi, ← hXi]
  have hwMem (i : Fin k) : w.slot i ∈ L.singleAcceptSet i (x (ℓ i)) (stOf i) := by
    obtain ⟨hS, -, hcS, -⟩ := (L.slotStep_eq_some_iff hb i (stOf i) (w.slot i) (X i) (ℓ i)).mp (hstep_i i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, X i, hS, hcS⟩
  let cs : ∀ i : Fin k, Fin (L.singleAcceptCard i) := fun i =>
    L.singleAcceptEquiv i (x (ℓ i)) (stOf i) ⟨w.slot i, hwMem i⟩
  refine ⟨cs, ?_⟩
  -- Prove by induction on `r ≤ k` that `simSlotsAux` matches `(stOf, X, w.slot)` on `< r`:
  have hind : ∀ (r : ℕ) (hr : r ≤ k) (u : L.PoolState r) (ℓr : Fin k → Fin N)
      (Xr : ∀ i : Fin k, L.SubSet i),
      L.runSlotsAux x w r hr = some (u, ℓr, Xr) →
      (L.simSlotsAux (fun i => x (ℓ i)) cs r hr).1 = u ∧
      (∀ j : Fin k, j.val < r →
        (L.simSlotsAux (fun i => x (ℓ i)) cs r hr).2.1 j = X j ∧
        (L.simSlotsAux (fun i => x (ℓ i)) cs r hr).2.2 j = w.slot j) := by
    intro r
    induction r with
    | zero =>
      intro hr u ℓr Xr h
      simp only [runSlotsAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, -, -⟩
      exact ⟨rfl, fun _ hj => by omega⟩
    | succ r ih =>
      intro hr u ℓr Xr h
      let i : Fin k := ⟨r, hr⟩
      obtain ⟨ℓi, Xi, hrui, -⟩ := hstSpec i
      unfold runSlotsAux at h
      rw [hrui, Option.bind_some] at h
      dsimp only at h
      have hsi := hstep_i i
      rw [hsi, Option.bind_some] at h
      split_ifs at h with hS
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      obtain ⟨hu_eq, hprev_eq⟩ := ih (Nat.le_of_succ_le hr) (stOf i) ℓi Xi hrui
      have hcs_val :
          ((L.singleAcceptEquiv i (x (ℓ i)) (L.simSlotsAux (fun j => x (ℓ j)) cs r
              (Nat.le_of_succ_le hr)).1).symm (cs i)).val = w.slot i := by
        have hEq : ∀ (u₁ u₂ : L.PoolState i.val) (hc : w.slot i ∈ L.singleAcceptSet i (x (ℓ i)) u₁),
            u₁ = u₂ →
            ((L.singleAcceptEquiv i (x (ℓ i)) u₂).symm
              (L.singleAcceptEquiv i (x (ℓ i)) u₁ ⟨w.slot i, hc⟩)).val = w.slot i := by
          rintro u₁ _ hc rfl; simp
        exact hEq (stOf i) _ (hwMem i) hu_eq.symm
      obtain ⟨hS_mem, hℓi_mem, hwX, hprev_none⟩ :=
        (L.slotStep_eq_some_iff hb i (stOf i) (w.slot i) (X i) (ℓ i)).mp hsi
      have hfirst : ∀ (u' : L.PoolState i.val) (hu' : u' = stOf i)
          (c' : L.SubSet i → C) (hc' : c' = w.slot i),
          firstFin (fun s : Fin (L.m i) =>
            decide (c' ((L.availEquiv i u').symm s).val ∈ L.A i (x (ℓ i)))) =
          some (L.availEquiv i (stOf i) ⟨X i, hS_mem⟩) := by
        rintro _ rfl _ rfl
        rw [firstFin_eq_some_iff]
        refine ⟨by simp [hwX], fun s' hs' => ?_⟩
        simp only [decide_eq_false_iff_not]
        exact hprev_none s' hs' (ℓ i) hℓi_mem
      have hS0_eq : ∀ (u' : L.PoolState i.val) (hu' : u' = stOf i)
          (c' : L.SubSet i → C) (hc' : c' = w.slot i)
          (hne : firstFin (fun s : Fin (L.m i) =>
            decide (c' ((L.availEquiv i u').symm s).val ∈ L.A i (x (ℓ i)))) ≠ none),
          ((L.availEquiv i u').symm
            ((firstFin (fun s : Fin (L.m i) =>
              decide (c' ((L.availEquiv i u').symm s).val ∈ L.A i (x (ℓ i))))).get
              (Option.isSome_iff_ne_none.mpr hne))).val = X i := by
        intro u' hu' c' hc' hne
        subst hu' hc'
        have hf := hfirst (stOf i) rfl (w.slot i) rfl
        simp [hf]
      have hnext_eq : ∀ (u' : L.PoolState i.val) (hu' : u' = stOf i)
          (S' : L.SubSet i) (hS' : S' = X i)
          (h1 : S' ∈ L.availSet i u'.val) (h2 : X i ∈ L.availSet i (stOf i).val),
          L.nextPoolState i u' S' h1 = L.nextPoolState i (stOf i) (X i) h2 := by
        rintro _ rfl _ rfl _ _; rfl
      have hne : firstFin (fun s : Fin (L.m i) =>
          decide (((L.singleAcceptEquiv i (x (ℓ i))
            (L.simSlotsAux (fun j => x (ℓ j)) cs r (Nat.le_of_succ_le hr)).1).symm (cs i)).val
            ((L.availEquiv i
              (L.simSlotsAux (fun j => x (ℓ j)) cs r (Nat.le_of_succ_le hr)).1).symm s).val ∈
            L.A i (x (ℓ i)))) ≠ none := by
        rw [hfirst _ hu_eq _ hcs_val]; simp
      have hS0 := hS0_eq _ hu_eq _ hcs_val hne
      unfold simSlotsAux
      dsimp only
      constructor
      · exact hnext_eq _ hu_eq _ hS0 _ hS
      · intro j hj
        by_cases hjeq : j = i
        · subst hjeq
          refine ⟨?_, ?_⟩
          · split_ifs with h
            · exact hS0
            · exact absurd rfl h
          · split_ifs with h
            · exact hcs_val
            · exact absurd rfl h
        · have hjlt : j.val < r := by
            have : j.val ≠ r := fun he => hjeq (Fin.ext he)
            omega
          refine ⟨?_, ?_⟩
          · split_ifs with h
            · exact absurd h hjeq
            · exact (hprev_eq j hjlt).1
          · split_ifs with h
            · exact absurd h hjeq
            · exact (hprev_eq j hjlt).2
  have hfinal := hind k le_rfl uK ℓ X hrun
  exact ⟨funext fun j => (hfinal.2 j j.isLt).1, funext fun j => (hfinal.2 j j.isLt).2⟩

/-- **Proposition 3, Case 2 (`SimSubset` + slot-factor multiplication) inside `Script.Construction`:**
    PQSB-Legacy multi-slot search over a shared auxiliary pool is `(∏ i, Γ_i)`-simulatable by
    `L.simulator` (`Qs = 0` queries to `H`). -/
theorem simulatable : L.constructionInj.Simulatable L.simulator L.gamma := by
  classical
  have : NeZero L.prodICard := ⟨L.prodICard_pos.ne'⟩
  have : NeZero L.prodSingleAccept := ⟨L.prodSingleAccept_pos.ne'⟩
  refine ⟨?_, ?_⟩
  · intro H key s hs
    unfold simulator at hs
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hs
    obtain ⟨eIdx, -, cIdx, -, rfl⟩ := hs
    let ℓ : Fin k → Fin N := (L.eEquiv.symm eIdx).val
    let cs : ∀ i : Fin k, Fin (L.singleAcceptCard i) := L.cTupleEquiv.symm cIdx
    let sel1 : Fin k → Sel N d := fun i => (ℓ i, ⟨0, Nat.zero_lt_succ d⟩)
    let s1 : Fin k → Val X V := fun i => L.baseScheme.sign H key (Fin.castAdd L.numAux i) (sel1 i)
    let xs : Fin k → X := fun i => (revealedSecret (s1 i)).getD L.defaultX
    let st := L.simSlotsAux xs cs k le_rfl
    let s2 : Fin L.numAux → Val X V :=
      fun j => L.baseScheme.sign H key (Fin.natAdd k j) (L.auxSel st.2.1 j)
    refine ⟨(L.combineSel ℓ st.2.1, Fin.addCases s1 s2), ⟨st.2.2⟩, ?_⟩
    change SimTree.run L.baseScheme H key _ Requests.empty = _
    rw [requestSplit_run L.baseScheme (fun _ _ _ => rfl) H key]
    congr 2
    funext i
    dsimp only [Construction.full, constructionInj, id_eq, combineSel, s1, s2, xs, st, sel1, ℓ, cs]
    cases i using Fin.addCases <;> simp
  · intro H key E
    by_cases hcond : key.2 = commit H key.1 ∧ InBuckets L.bucket key.1
    · rcases hcond with ⟨hk, hb⟩
      rw [L.round_success_eq H key hk hb]
      let Dom := Fin L.prodICard × Fin L.prodSingleAccept
      let mkOut : Dom → L.Payload × L.Chal := fun p =>
        let ℓ : Fin k → Fin N := (L.eEquiv.symm p.1).val
        let cs : ∀ i : Fin k, Fin (L.singleAcceptCard i) := L.cTupleEquiv.symm p.2
        let st := L.simSlotsAux (fun i => key.1 (ℓ i)) cs k le_rfl
        let sel := L.combineSel ℓ st.2.1
        ((sel, fun i => honestVal H key.1 (sel i).1 (sel i).2), ⟨st.2.2⟩)
      have hlhs : Pr{let w ← $ᵗ L.Chal}[
            ∃ g, L.constructionInj.search H key w = some g ∧ (g, w) ∈ E] =
          ((Finset.univ.filter fun w : L.Chal =>
            ∃ g, L.legacySearch H key w = some g ∧ (g, w) ∈ E).card : ℝ≥0∞) /
            ((∏ i : Fin k, Fintype.card C ^ L.M i : ℕ) : ℝ≥0∞) := by
        rw [prEvent_uniformSample_eq_card_div, card_legacyChal]
        simp [constructionInj]
      have hsim : Pr{let s ← L.simulator (L.constructionInj.base.pk key)}[
            ∃ o ∈ L.constructionInj.simOut H key s, o ∈ E] =
          ((Finset.univ.filter fun p : Dom => mkOut p ∈ E).card : ℝ≥0∞) /
            ((∏ i : Fin k, (L.I i).card * L.singleAcceptCard i : ℕ) : ℝ≥0∞) := by
        have hrew : Pr{let s ← L.simulator (L.constructionInj.base.pk key)}[
              ∃ o ∈ L.constructionInj.simOut H key s, o ∈ E] =
            Pr{let p ← $ᵗ Dom}[mkOut p ∈ E] := by
          unfold simulator
          simp only [prEvent_norm]
          rw [SampleableType.prEvent_uniformSample_prod]
          refine prEvent_bind_congr' _ _ _ fun eIdx => ?_
          refine prEvent_congr ($ᵗ Fin L.prodSingleAccept) _ _ fun cIdx => ?_
          simp only [Construction.simOut, constructionInj]
          rw [requestSplit_run L.baseScheme (fun _ _ _ => rfl) H key]
          have hsign : ∀ i n, L.baseScheme.sign H key i n = honestVal H key.1 n.1 n.2 :=
            fun _ _ => rfl
          have hxs : ∀ (ℓ : Fin k → Fin N),
              (fun i : Fin k => (revealedSecret (honestVal H key.1 (ℓ i) ⟨0, Nat.zero_lt_succ d⟩)).getD L.defaultX) =
              fun i => key.1 (ℓ i) := fun _ => rfl
          have hadd : ∀ (ℓ : Fin k → Fin N) (X : ∀ i : Fin k, L.SubSet i),
              Fin.addCases (fun i => honestVal H key.1 (ℓ i) ⟨0, Nat.zero_lt_succ d⟩)
                (fun j => honestVal H key.1 (L.auxSel X j).1 (L.auxSel X j).2) =
              fun i => honestVal H key.1 (L.combineSel ℓ X i).1 (L.combineSel ℓ X i).2 := by
            intro ℓ X; funext i; cases i using Fin.addCases <;> simp [combineSel]
          simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left',
            hsign, hxs, hadd, mkOut]
        rw [hrew, prEvent_uniformSample_eq_card_div, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin]
        unfold prodICard prodSingleAccept
        rw [Finset.prod_mul_distrib]
      -- Construct injection from real successful `w` to simulator coins `p : Dom` using `simSlotsAux_recovers`:
      have hcard_le :
          (Finset.univ.filter fun w : L.Chal =>
            ∃ g, L.legacySearch H key w = some g ∧ (g, w) ∈ E).card ≤
          (Finset.univ.filter fun p : Dom => mkOut p ∈ E).card := by
        have hlift : ∀ w : L.Chal, (∃ g, L.legacySearch H key w = some g ∧ (g, w) ∈ E) →
            ∃ p : Dom, mkOut p = (Option.getD (L.legacySearch H key w)
              (L.combineSel (fun i => (L.I_nonempty i).choose) L.defaultSubSet,
               fun _ => Sum.inl L.defaultX), w) ∧ mkOut p ∈ E := by
          intro w ⟨g, hg, hE⟩
          have hg' := hg
          unfold legacySearch at hg'
          simp only [hk, hb, and_self, ↓reduceDIte] at hg'
          rcases Option.map_eq_some_iff.mp hg' with ⟨⟨uK, ℓ, X⟩, hrun, rfl⟩
          have hℓ : ∀ i, ℓ i ∈ L.I i := fun i =>
            (L.runSlotsAux_step_spec hb w k le_rfl uK ℓ X hrun i i.isLt).1
          obtain ⟨cs, hXeq, hweq⟩ := L.simSlotsAux_recovers hb w ℓ X uK hrun
          let p : Dom := (L.eEquiv ⟨ℓ, Fintype.mem_piFinset.mpr hℓ⟩, L.cTupleEquiv cs)
          have hmk : mkOut p =
              ((L.combineSel ℓ X, fun i => honestVal H key.1 (L.combineSel ℓ X i).1 (L.combineSel ℓ X i).2), w) := by
            dsimp only [mkOut, p]
            simp only [Equiv.symm_apply_apply]
            have hw' : LegacyChal.mk (L.simSlotsAux (fun i => key.1 (ℓ i)) cs k le_rfl).2.2 = w := by
              rw [hweq]
            rw [hXeq, hw']
          refine ⟨p, ?_, hmk.symm ▸ hE⟩
          rw [hg, Option.getD_some, hmk]
        let f : L.Chal → Dom := fun w =>
          if hw : ∃ g, L.legacySearch H key w = some g ∧ (g, w) ∈ E then
            (hlift w hw).choose
          else (⟨0, L.prodICard_pos⟩, ⟨0, L.prodSingleAccept_pos⟩)
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro w hw
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          simp only [f, hw, ↓reduceDIte]
          exact (hlift w hw).choose_spec.2
        · intro w₁ hw₁ w₂ hw₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
          simp only [f, hw₁, hw₂, ↓reduceDIte] at heq
          have h1 := (hlift w₁ hw₁).choose_spec.1
          have h2 := (hlift w₂ hw₂).choose_spec.1
          have h2' := congrArg Prod.snd (h1.symm.trans (congrArg mkOut heq |>.trans h2))
          exact h2'
      rw [hlhs, hsim]
      have hgt : L.gamma * L.theta =
          ((∏ i : Fin k, (L.I i).card * L.singleAcceptCard i : ℕ) : ℝ≥0∞) /
          ((∏ i : Fin k, Fintype.card C ^ L.M i : ℕ) : ℝ≥0∞) := by
        unfold gamma theta gammaSlot thetaSlot singleAcceptCard
        rw [← Finset.prod_mul_distrib, Nat.cast_prod, Nat.cast_prod,
          ← ENNReal.prod_div_distrib (fun _ _ _ _ _ => Or.inr (ENNReal.natCast_ne_top _))]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hpos : 0 < Fintype.card C ^ L.m i - (Fintype.card C - (L.I i).card * L.a i) ^ L.m i := by
          have h := L.slotSuccessCard_pos i
          unfold slotSuccessCard at h
          exact (Nat.mul_pos_iff_of_pos_right (Nat.pow_pos (Fintype.card_pos (α := C)))).mp h
        have hs0 : ((Fintype.card C ^ L.m i -
            (Fintype.card C - (L.I i).card * L.a i) ^ L.m i : ℕ) : ℝ≥0∞) ≠ 0 :=
          Nat.cast_ne_zero.mpr hpos.ne'
        have hstop : ((Fintype.card C ^ L.m i -
            (Fintype.card C - (L.I i).card * L.a i) ^ L.m i : ℕ) : ℝ≥0∞) ≠ ⊤ :=
          ENNReal.natCast_ne_top _
        have hpow : Fintype.card C ^ L.M i =
            Fintype.card C ^ L.m i * Fintype.card C ^ (L.M i - L.m i) := by
          rw [← pow_add, Nat.add_sub_of_le (L.m_le_M_uncond i)]
        have hne0 : ((Fintype.card C ^ (L.M i - L.m i) : ℕ) : ℝ≥0∞) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.pow_pos (Fintype.card_pos (α := C))).ne'
        have hnetop : ((Fintype.card C ^ (L.M i - L.m i) : ℕ) : ℝ≥0∞) ≠ ⊤ :=
          ENNReal.natCast_ne_top _
        conv_rhs =>
          rw [hpow, ← mul_assoc, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
            ENNReal.mul_div_mul_right _ _ hne0 hnetop]
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
          ← mul_assoc _ ((Fintype.card C ^ L.m i -
            (Fintype.card C - (L.I i).card * L.a i) ^ L.m i : ℕ) : ℝ≥0∞),
          ENNReal.inv_mul_cancel hs0 hstop, one_mul, Nat.cast_mul]
      rw [hgt]
      have hM0 : ((∏ i : Fin k, (L.I i).card * L.singleAcceptCard i : ℕ) : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.prod_pos fun i _ =>
          Nat.mul_pos (L.I_nonempty i).card_pos (L.singleAcceptCard_pos i)).ne'
      have hMtop : ((∏ i : Fin k, (L.I i).card * L.singleAcceptCard i : ℕ) : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.natCast_ne_top _
      have hrhs_eq :
          (((∏ i : Fin k, (L.I i).card * L.singleAcceptCard i : ℕ) : ℝ≥0∞) /
            ((∏ i : Fin k, Fintype.card C ^ L.M i : ℕ) : ℝ≥0∞)) *
          (((Finset.univ.filter fun p : Dom => mkOut p ∈ E).card : ℝ≥0∞) /
            ((∏ i : Fin k, (L.I i).card * L.singleAcceptCard i : ℕ) : ℝ≥0∞)) =
          ((Finset.univ.filter fun p : Dom => mkOut p ∈ E).card : ℝ≥0∞) /
            ((∏ i : Fin k, Fintype.card C ^ L.M i : ℕ) : ℝ≥0∞) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        calc _ = (((∏ i : Fin k, (L.I i).card * L.singleAcceptCard i : ℕ) : ℝ≥0∞) *
              ((∏ i : Fin k, (L.I i).card * L.singleAcceptCard i : ℕ) : ℝ≥0∞)⁻¹) *
              ((Finset.univ.filter fun p : Dom => mkOut p ∈ E).card : ℝ≥0∞) *
              ((∏ i : Fin k, Fintype.card C ^ L.M i : ℕ) : ℝ≥0∞)⁻¹ := by ring
          _ = _ := by rw [ENNReal.mul_inv_cancel hM0 hMtop, one_mul]
      rw [hrhs_eq]
      exact ENNReal.div_le_div_right (Nat.cast_le.mpr hcard_le) _
    · have hzero : Pr{let w ← $ᵗ L.Chal}[
          ∃ g, L.constructionInj.search H key w = some g ∧ (g, w) ∈ E] = 0 :=
        prEvent_eq_zero_of_forall_not _ _ fun w ⟨g, hg, _⟩ => by
          change L.legacySearch H key w = some g at hg
          simp [legacySearch, hcond] at hg
      rw [hzero]
      exact zero_le

/-- **Section 6.2.2 fixed-selection proof (`scalar_selection_fixed` + `aux_selection_fixed`, `μ = 1`):**
    for any released payload `g₀` (from a shared `auxPool` with distinct chain depths `auxDepth i`)
    and any valid variant `g` on an injective commitment key:
    1. every scalar entry `(g.1 (scIdx i)).1` equals `(g₀.1 (scIdx i)).1` and reveals `key.1 (ℓ₀ i)`, AND
    2. every auxiliary subset `chosenSubset g.1 i` equals `chosenSubset g₀.1 i` (proved by
       depth-ordered strong induction + cardinality + global disjointness!). -/
theorem variant_selections_fixed {H : In X V d → V} {key : (Fin N → X) × (Fin N → V)}
    (hk : key.2 = commit H key.1) (hb : InBuckets L.bucket key.1) (hpk : Function.Injective key.2)
    {w₀ : L.Chal} {g₀ : L.Payload}
    (hw₀ : L.legacySearch H key w₀ = some g₀)
    {g : L.Payload}
    (hmall : g ∈ L.baseScheme.mall H key.2 (L.constructionInj.full g₀)) :
    (∀ i : Fin k, (g.1 (L.scIdx i)).1 = (g₀.1 (L.scIdx i)).1 ∧
      g.2 (L.scIdx i) = Sum.inl (key.1 (g₀.1 (L.scIdx i)).1)) ∧
    (∀ i : Fin k, L.chosenSubset g.1 i = L.chosenSubset g₀.1 i) := by
  classical
  unfold legacySearch at hw₀
  simp only [hk, hb, and_self, ↓reduceDIte] at hw₀
  rcases Option.map_eq_some_iff.mp hw₀ with ⟨⟨uK, ℓ₀, X₀⟩, hrun₀, rfl⟩
  have hℓ₀_mem : ∀ i : Fin k, ℓ₀ i ∈ L.I i := fun i =>
    (L.runSlotsAux_step_spec hb w₀ k le_rfl uK ℓ₀ X₀ hrun₀ i i.isLt).1
  have hmall' : (g.1, g.2) ∈ L.baseScheme.mall H (commit H key.1)
      (fun j => some (L.combineSel ℓ₀ X₀ j,
        honestVal H key.1 (L.combineSel ℓ₀ X₀ j).1 (L.combineSel ℓ₀ X₀ j).2)) := by
    unfold Construction.full at hmall
    simpa only [constructionInj, baseScheme, hk, id_eq, Prod.mk.eta] using hmall
  have hder := hashChain_mall_entry_le (bucketSecrets L.bucket) (fun _ _ _ => true)
    L.adm (Nat.add_pos_left L.hk L.numAux) H key.1 (hk ▸ hpk) _ _ (fun _ => rfl) g.1 g.2 hmall'
  have hadm := of_decide_eq_true hder.1
  rcases hadm with ⟨hdep0, hinj_sc, helig_sc, haux_prop, hinj_aux⟩
  -- Part 1: scalar_selection_fixed
  have hdisc_sc : ∀ i : Fin k, ∃ j : Fin k, (g.1 (L.scIdx i)).1 = ℓ₀ j := by
    intro i
    obtain ⟨-, idx, hidx1, -⟩ := hder.2 (L.scIdx i)
    obtain ⟨j', -, hj'I⟩ := helig_sc i
    cases idx using Fin.addCases with
    | left j =>
      simp only [combineSel, Fin.addCases_left] at hidx1
      exact ⟨j, hidx1⟩
    | right q =>
      simp only [combineSel, Fin.addCases_right, auxSel] at hidx1
      have hmem_aux : (g.1 (L.scIdx i)).1 ∈ L.auxPool := by
        rw [hidx1]
        exact (X₀ (L.auxEquiv.symm q).1).2.1
          (Finset.orderEmbOfFin_mem (X₀ (L.auxEquiv.symm q).1).val
            (X₀ (L.auxEquiv.symm q).1).2.2 (L.auxEquiv.symm q).2)
      exact absurd hmem_aux (Finset.disjoint_left.mp (L.auxPool_disj j') hj'I)
  have hsc_fixed : ∀ n : ℕ, ∀ i : Fin k, i.val = n → (g.1 (L.scIdx i)).1 = ℓ₀ i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hin
      obtain ⟨j, hj⟩ := hdisc_sc i
      obtain ⟨j', hj'i, hj'I⟩ := helig_sc i
      have hjj' : j = j' := by
        by_contra hne
        exact Finset.disjoint_left.mp (L.I_disj j j' hne) (hℓ₀_mem j) (hj ▸ hj'I)
      subst hjj'
      rcases eq_or_lt_of_le hj'i with rfl | hlt
      · exact hj
      · have hprev : (g.1 (L.scIdx j)).1 = ℓ₀ j :=
          ih j.val (by rw [← hin]; exact hlt) j rfl
        have heq : (g.1 (L.scIdx i)).1 = (g.1 (L.scIdx j)).1 := by rw [hj, hprev]
        exact absurd (hinj_sc heq) (ne_of_gt hlt)
  -- Part 2: aux_selection_fixed (genuine depth-ordered + cardinality + disjointness induction!)
  have hcard_X : ∀ i : Fin k, (L.chosenSubset g.1 i).card = L.t i := by
    intro i
    unfold chosenSubset
    rw [Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ heq
      have hsig := hinj_aux (a₁ := ⟨i, r₁⟩) (a₂ := ⟨i, r₂⟩) heq
      exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
  have hdisj_X : ∀ i j : Fin k, i ≠ j → Disjoint (L.chosenSubset g.1 i) (L.chosenSubset g.1 j) := by
    intro i j hne
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨r₁, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨r₂, -, heq⟩ := Finset.mem_image.mp h2
    have hsig := hinj_aux (a₁ := ⟨j, r₂⟩) (a₂ := ⟨i, r₁⟩) heq
    exact hne (Sigma.mk.inj_iff.mp hsig).1.symm
  have havail_X : ∀ i : Fin k, ∀ e ∈ L.chosenSubset g.1 i,
      ∃ j : Fin k, j ≤ i ∧ e ∈ (X₀ j).val := by
    intro i e he
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp he
    have hti : 0 < L.t i := Fin.pos r
    obtain ⟨-, idx, hidx1, hidx2⟩ := hder.2 (L.auxIdx i r)
    have hdep_i := (haux_prop i r).1
    have hpool_i := (haux_prop i r).2
    rw [hdep_i] at hidx2
    cases idx using Fin.addCases with
    | left j =>
      simp only [combineSel, Fin.addCases_left] at hidx1
      exact absurd hpool_i (Finset.disjoint_left.mp (L.auxPool_disj j) (hidx1 ▸ hℓ₀_mem j))
    | right q =>
      simp only [combineSel, Fin.addCases_right, auxSel] at hidx1 hidx2
      let p := L.auxEquiv.symm q
      have htp : 0 < L.t p.1 := Fin.pos p.2
      have hle : p.1 ≤ i := by
        by_contra hgt
        have hlt : i < p.1 := lt_of_not_ge hgt
        have hdlt := L.auxDepth_mono i p.1 hti htp hlt
        exact not_lt_of_ge hidx2 hdlt
      refine ⟨p.1, hle, ?_⟩
      rw [hidx1]
      exact Finset.orderEmbOfFin_mem (X₀ p.1).val (X₀ p.1).2.2 p.2
  have haux_fixed : ∀ n : ℕ, ∀ i : Fin k, i.val = n → L.chosenSubset g.1 i = (X₀ i).val := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hin
      have hsub : L.chosenSubset g.1 i ⊆ (X₀ i).val := by
        intro e he
        obtain ⟨j, hji, hej⟩ := havail_X i e he
        rcases eq_or_lt_of_le hji with rfl | hlt
        · exact hej
        · have hprev : L.chosenSubset g.1 j = (X₀ j).val :=
            ih j.val (by rw [← hin]; exact hlt) j rfl
          rw [← hprev] at hej
          exact absurd he (Finset.disjoint_left.mp (hdisj_X j i (ne_of_lt hlt)) hej)
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_X i, (X₀ i).2.2])
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h1 := hsc_fixed i.val i rfl
    have hval := (hder.2 (L.scIdx i)).1
    rw [hdep0 i, h1] at hval
    simp only [combineSel_scIdx]
    exact ⟨h1, hval⟩
  · rw [L.chosenSubset_combineSel ℓ₀ X₀ i]
    exact haux_fixed i.val i rfl

/-- **`μ = 1` ForgerBound for PQSB-Legacy:** `α = ∏ i, a_adv i / |C|`. -/
theorem forgerBound : L.constructionInj.ForgerBound L.alpha := by
  classical
  intro H key g₀ ⟨w₀, hw₀⟩
  by_cases hpk : Function.Injective key.2
  · have hcond : key.2 = commit H key.1 ∧ InBuckets L.bucket key.1 := by
      change L.legacySearch H key w₀ = some g₀ at hw₀
      unfold legacySearch at hw₀
      split_ifs at hw₀ with h
      · exact h
    rcases hcond with ⟨hk, hb⟩
    -- Extract the honest subsets `X₀ i` from `g₀`:
    have hg₀_sub : ∀ i : Fin k, L.chosenSubset g₀.1 i ⊆ L.auxPool ∧
        (L.chosenSubset g₀.1 i).card = L.t i := by
      change L.legacySearch H key w₀ = some g₀ at hw₀
      unfold legacySearch at hw₀
      simp only [hk, hb, and_self, ↓reduceDIte] at hw₀
      rcases Option.map_eq_some_iff.mp hw₀ with ⟨⟨uK, ℓ₀, X₀⟩, -, rfl⟩
      intro i
      rw [L.chosenSubset_combineSel ℓ₀ X₀ i]
      exact (X₀ i).2
    let X₀ : ∀ i : Fin k, L.SubSet i := fun i => ⟨L.chosenSubset g₀.1 i, hg₀_sub i⟩
    have hsub : Pr{let w ← $ᵗ L.Chal}[
          ∃ g, L.constructionInj.check (L.constructionInj.base.pk key) w g = true ∧
            L.constructionInj.base.verify H (L.constructionInj.base.pk key)
              (L.constructionInj.baseOf g).1 (L.constructionInj.baseOf g).2 = true ∧
            L.constructionInj.baseOf g ∈
              L.constructionInj.base.mall H (L.constructionInj.base.pk key)
                (L.constructionInj.full g₀)] ≤
        Pr{let w ← $ᵗ L.Chal}[
          ∀ i : Fin k, w.slot i (X₀ i) ∈ L.A_adv i (key.1 (g₀.1 (L.scIdx i)).1)] := by
      refine prEvent_mono _ _ _ fun w ⟨g, hchk, _, hmall⟩ => ?_
      have hfix := L.variant_selections_fixed hk hb hpk hw₀ hmall
      have hraw := of_decide_eq_true (Bool.and_eq_true_iff.mp hchk).2
      intro i
      obtain ⟨hsub_i, hcard_i, x, hxrev, hwx⟩ := hraw i
      have hfix2 := (hfix.1 i).2
      dsimp only [constructionInj, id_eq] at hfix2
      rw [hfix2, revealedSecret] at hxrev
      cases Option.some.inj hxrev
      have hS_eq : (⟨L.chosenSubset g.1 i, hsub_i, hcard_i⟩ : L.SubSet i) = X₀ i :=
        Subtype.ext (hfix.2 i)
      rwa [hS_eq] at hwx
    refine hsub.trans ?_
    rw [prEvent_uniformSample_eq_card_div, card_legacyChal]
    have hcard_eq : (Finset.univ.filter fun w : L.Chal =>
          ∀ i : Fin k, w.slot i (X₀ i) ∈ L.A_adv i (key.1 (g₀.1 (L.scIdx i)).1)).card =
        (Fintype.piFinset fun i : Fin k =>
          Fintype.piFinset fun S : L.SubSet i =>
            if S = X₀ i then L.A_adv i (key.1 (g₀.1 (L.scIdx i)).1) else Finset.univ).card := by
      refine Finset.card_nbij (fun w : L.Chal => w.slot) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Fintype.mem_piFinset] at hw ⊢
        intro i S
        split_ifs with hS
        · subst hS; exact hw i
        · exact Finset.mem_univ _
      · intro w₁ _ w₂ _ h
        exact LegacyChal.ext h
      · intro f hf
        simp only [Finset.mem_coe, Fintype.mem_piFinset] at hf
        refine ⟨⟨f⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        simpa using hf i (X₀ i)
    rw [hcard_eq, Fintype.card_piFinset]
    have hMpos : ∀ i : Fin k, 0 < L.M i := fun i => lt_of_lt_of_le (L.m_pos i) (L.m_le_M_uncond i)
    have hslot : ∀ i : Fin k,
        (Fintype.piFinset fun S : L.SubSet i =>
          if S = X₀ i then L.A_adv i (key.1 (g₀.1 (L.scIdx i)).1) else Finset.univ).card ≤
        L.a_adv i * Fintype.card C ^ (L.M i - 1) := by
      intro i
      rw [Fintype.card_piFinset]
      have hsplit : (∏ S : L.SubSet i,
            (if S = X₀ i then L.A_adv i (key.1 (g₀.1 (L.scIdx i)).1) else Finset.univ).card) =
          (L.A_adv i (key.1 (g₀.1 (L.scIdx i)).1)).card *
            ∏ S ∈ Finset.univ.erase (X₀ i), (Finset.univ : Finset C).card := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (X₀ i))]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun S hS => ?_
        simp [Finset.ne_of_mem_erase hS]
      rw [hsplit, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Finset.card_univ]
      exact Nat.mul_le_mul_right _ (L.A_adv_card i _)
    have hcard_le :
        (∏ i : Fin k, (Fintype.piFinset fun S : L.SubSet i =>
          if S = X₀ i then L.A_adv i (key.1 (g₀.1 (L.scIdx i)).1) else Finset.univ).card) ≤
        ∏ i : Fin k, (L.a_adv i * Fintype.card C ^ (L.M i - 1)) :=
      Finset.prod_le_prod fun i _ => hslot i
    have hC0 : (Fintype.card C : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos (α := C)).ne'
    have hCtop : (Fintype.card C : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc ((∏ i : Fin k, (Fintype.piFinset fun S : L.SubSet i =>
            if S = X₀ i then L.A_adv i (key.1 (g₀.1 (L.scIdx i)).1) else Finset.univ).card : ℕ) : ℝ≥0∞) /
          ((∏ i : Fin k, Fintype.card C ^ L.M i : ℕ) : ℝ≥0∞)
        ≤ ((∏ i : Fin k, (L.a_adv i * Fintype.card C ^ (L.M i - 1)) : ℕ) : ℝ≥0∞) /
          ((∏ i : Fin k, Fintype.card C ^ L.M i : ℕ) : ℝ≥0∞) :=
          ENNReal.div_le_div_right (Nat.cast_le.mpr hcard_le) _
      _ = L.alpha := by
          unfold alpha
          rw [Nat.cast_prod, Nat.cast_prod,
            ← ENNReal.prod_div_distrib (fun _ _ _ _ _ => Or.inr (ENNReal.natCast_ne_top _))]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hM1 : L.M i = (L.M i - 1) + 1 := (Nat.sub_add_cancel (hMpos i)).symm
          conv_lhs => rw [hM1]
          push_cast
          rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (pow_ne_zero _ hC0))
            (Or.inl (ENNReal.pow_ne_top hCtop))]
          calc ((L.a_adv i : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞) ^ (L.M i - 1)) *
                (((Fintype.card C : ℝ≥0∞) ^ (L.M i - 1))⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹)
              = (L.a_adv i : ℝ≥0∞) *
                ((Fintype.card C : ℝ≥0∞) ^ (L.M i - 1) * ((Fintype.card C : ℝ≥0∞) ^ (L.M i - 1))⁻¹) *
                (Fintype.card C : ℝ≥0∞)⁻¹ := by ring
            _ = (L.a_adv i : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
                rw [ENNReal.mul_inv_cancel (pow_ne_zero _ hC0) (ENNReal.pow_ne_top hCtop), mul_one]
  · have hzero : Pr{let w ← $ᵗ L.Chal}[
        ∃ g, L.constructionInj.check (L.constructionInj.base.pk key) w g = true ∧
          L.constructionInj.base.verify H (L.constructionInj.base.pk key)
            (L.constructionInj.baseOf g).1 (L.constructionInj.baseOf g).2 = true ∧
          L.constructionInj.baseOf g ∈
            L.constructionInj.base.mall H (L.constructionInj.base.pk key)
              (L.constructionInj.full g₀)] = 0 :=
      prEvent_eq_zero_of_forall_not _ _ fun w ⟨g, hchk, _, _⟩ => by
        simp only [constructionInj, checkInj, baseScheme, HashChain.pk_eq, Bool.and_eq_true,
          decide_eq_true_eq] at hchk
        exact hpk hchk.1
    rw [hzero]
    exact zero_le

/-- **End-to-End PQSB-Legacy One-Time Unforgeability (Finite Cap `T ≥ 1`, Unrestricted Verifier):**
    Stitches together `Script.Construction` (Theorem 2, `unforgeable_uniform`) +
    `Malleable.HashChain` (Proposition 1, `E = N * (d + 1)` links) +
    `bucketSecrets` (`ε = |B|⁻¹`, strict injectivity) + `SimSubset` (`Γ = ∏ i, Γ_i`, `Qs = 0`,
    shared `auxPool`) + `μ = 1` depth-ordered `ForgerBound` (`α = ∏ i, a_adv i / |C|`) +
    keygen collision lift. -/
theorem pqsb_legacy_end_to_end_finite {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] [Nonempty R]
    (T Qc Qh : ℕ) (hT : 0 < T)
    (adv : Introspection.Script.Adversary (In X V d) V (Fin N → V) M R L.Chal L.Payload)
    (hQc : ∀ p, ∀ a ∈ support (adv p), a.Within Qc)
    (hQh : ∀ p, ∀ a ∈ support (adv p), a.HashWithin Qh) :
    let E := N * (d + 1)
    let baseBound :=
      (Qh + 1 : ℝ≥0∞) * (E : ℝ≥0∞) * (2 * (Fintype.card V : ℝ≥0∞)⁻¹ + (Fintype.card B : ℝ≥0∞)⁻¹) +
        ((E.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹
    L.constructionRaw.advantage T adv ≤
      (L.gamma + (1 - L.theta) ^ T) * baseBound +
      (Qc * L.theta⁻¹ + L.theta⁻¹ * L.theta⁻¹ : ℝ≥0∞) / Fintype.card R +
      (Qc + 1 : ℝ≥0∞) * L.alpha +
      ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  intro E baseBound
  have hinj := bucketSecrets_injective L.bucket L.bucket_disj
  have hguess := bucketSecrets_guessBound L.bucket L.bucket_disj
  have hB1_within : ∀ p, ∀ t ∈ support (L.constructionInj.simReduction L.simulator adv p),
      t.Within Qh := by
    simpa only [add_zero] using
      L.constructionInj.simReduction_within L.simulator adv Qh 0 hQh L.simulator_within_zero
  have hB2_within : ∀ p, ∀ t ∈ support (L.constructionInj.botReduction adv p),
      t.Within Qh :=
    L.constructionInj.botReduction_within adv Qh hQh
  have hB1 : Malleable.advantage L.baseScheme (L.constructionInj.simReduction L.simulator adv) ≤
      baseBound :=
    HashChain.advantage_le_of_injective (bucketSecrets L.bucket) (fun _ _ _ => true)
      L.adm (Nat.add_pos_left L.hk L.numAux) (Fintype.card B : ℝ≥0∞)⁻¹ hguess hinj _ Qh hB1_within
  have hB2 : Malleable.advantage L.baseScheme (L.constructionInj.botReduction adv) ≤ baseBound :=
    HashChain.advantage_le_of_injective (bucketSecrets L.bucket) (fun _ _ _ => true)
      L.adm (Nat.add_pos_left L.hk L.numAux) (Fintype.card B : ℝ≥0∞)⁻¹ hguess hinj _ Qh hB2_within
  have hmain := L.constructionInj.unforgeable_uniform L.simulator L.alpha L.gamma L.theta
    L.forgerBound L.simulatable L.round_success_ge T Qc hT adv hQc
  have hlift := advantage_raw_le_inj_add_collision (bucketSecrets L.bucket) hinj
    (fun _ _ _ => true) L.adm (Nat.add_pos_left L.hk L.numAux)
    L.constructionRaw L.constructionInj rfl rfl rfl rfl
    (fun p w g hp => by simp [constructionRaw, constructionInj, checkInj, hp]) T adv
  calc L.constructionRaw.advantage T adv
      ≤ L.constructionInj.advantage T adv +
          ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := hlift
    _ ≤ (L.gamma * Malleable.advantage L.baseScheme (L.constructionInj.simReduction L.simulator adv) +
          (1 - L.theta) ^ T * Malleable.advantage L.baseScheme (L.constructionInj.botReduction adv) +
          (Qc * L.theta⁻¹ + L.theta⁻¹ * L.theta⁻¹ : ℝ≥0∞) / Fintype.card R +
          (Qc + 1 : ℝ≥0∞) * L.alpha) +
          ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ :=
        add_le_add hmain le_rfl
    _ ≤ (L.gamma * baseBound + (1 - L.theta) ^ T * baseBound +
          (Qc * L.theta⁻¹ + L.theta⁻¹ * L.theta⁻¹ : ℝ≥0∞) / Fintype.card R +
          (Qc + 1 : ℝ≥0∞) * L.alpha) +
          ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
        gcongr
    _ = _ := by ring

/-- **End-to-End PQSB-Legacy One-Time Unforgeability (Unbounded `T → ∞`, No `B₂` Term):**
    Since `0 < L.theta`, the `T → ∞` limit eliminates the `B₂` timeout term completely. -/
theorem pqsb_legacy_end_to_end_unbounded {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] [Nonempty R]
    (Qc Qh : ℕ)
    (adv : Introspection.Script.Adversary (In X V d) V (Fin N → V) M R L.Chal L.Payload)
    (hQc : ∀ p, ∀ a ∈ support (adv p), a.Within Qc)
    (hQh : ∀ p, ∀ a ∈ support (adv p), a.HashWithin Qh) :
    let E := N * (d + 1)
    let baseBound :=
      (Qh + 1 : ℝ≥0∞) * (E : ℝ≥0∞) * (2 * (Fintype.card V : ℝ≥0∞)⁻¹ + (Fintype.card B : ℝ≥0∞)⁻¹) +
        ((E.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹
    L.constructionRaw.unboundedAdvantage adv ≤
      L.gamma * baseBound +
      (Qc * L.theta⁻¹ + L.theta⁻¹ * L.theta⁻¹ : ℝ≥0∞) / Fintype.card R +
      (Qc + 1 : ℝ≥0∞) * L.alpha +
      ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  intro E baseBound
  have hinj := bucketSecrets_injective L.bucket L.bucket_disj
  have hguess := bucketSecrets_guessBound L.bucket L.bucket_disj
  have hB1_within : ∀ p, ∀ t ∈ support (L.constructionInj.simReduction L.simulator adv p),
      t.Within Qh := by
    simpa only [add_zero] using
      L.constructionInj.simReduction_within L.simulator adv Qh 0 hQh L.simulator_within_zero
  have hB1 : Malleable.advantage L.baseScheme (L.constructionInj.simReduction L.simulator adv) ≤
      baseBound :=
    HashChain.advantage_le_of_injective (bucketSecrets L.bucket) (fun _ _ _ => true)
      L.adm (Nat.add_pos_left L.hk L.numAux) (Fintype.card B : ℝ≥0∞)⁻¹ hguess hinj _ Qh hB1_within
  have hmain := L.constructionInj.unforgeable_unbounded L.simulator L.alpha L.gamma L.theta
    L.forgerBound L.simulatable L.theta_pos L.round_success_ge Qc adv hQc
  have hlift := unboundedAdvantage_raw_le_inj_add_collision (bucketSecrets L.bucket) hinj
    (fun _ _ _ => true) L.adm (Nat.add_pos_left L.hk L.numAux)
    L.constructionRaw L.constructionInj rfl rfl rfl rfl
    (fun p w g hp => by simp [constructionRaw, constructionInj, checkInj, hp]) adv
  calc L.constructionRaw.unboundedAdvantage adv
      ≤ L.constructionInj.unboundedAdvantage adv +
          ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := hlift
    _ ≤ (L.gamma * Malleable.advantage L.baseScheme (L.constructionInj.simReduction L.simulator adv) +
          (Qc * L.theta⁻¹ + L.theta⁻¹ * L.theta⁻¹ : ℝ≥0∞) / Fintype.card R +
          (Qc + 1 : ℝ≥0∞) * L.alpha) +
          ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ :=
        add_le_add hmain le_rfl
    _ ≤ (L.gamma * baseBound +
          (Qc * L.theta⁻¹ + L.theta⁻¹ * L.theta⁻¹ : ℝ≥0∞) / Fintype.card R +
          (Qc + 1 : ℝ≥0∞) * L.alpha) +
          ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
        gcongr

end LegacyParams
end Legacy

/-! ## 6. Non-vacuous finite sanity fixtures (completeness + `0 < θ` + `α < 1`) -/

namespace SanityFixtures

/-- Tiny concrete `SegWitParams` fixture (`N = 3, h = 1, c = 1`, `X = Fin 3 × Fin 2`,
    `C = Fin 4`, `a = 1`, `a_adv = 1`, `μ = 1`) demonstrating that all `SegWitParams` hypotheses
    are simultaneously satisfiable with `0 < θ`, `α = 1/4 < 1`, and honest completeness. -/
def segwitFixture : SegWitParams 3 1 1 (Fin 3 × Fin 2) Bool (Fin 2) (Fin 4) where
  hh := by omega
  bucket e b := (e, b)
  bucket_disj _ _ _ _ h := Prod.mk.inj h
  A _ x := {⟨x.1.val, Nat.lt_trans x.1.isLt (by decide)⟩}
  a _ := 1
  a_pos _ := by omega
  A_card _ _ := by simp
  A_disj _ j₁ _ j₂ _ hne := Finset.disjoint_singleton.mpr fun h =>
    hne (Fin.ext (congrArg (Fin.val (n := 4)) h))
  A_adv _ x := {⟨x.1.val, Nat.lt_trans x.1.isLt (by decide)⟩}
  a_adv _ := 1
  A_adv_card _ _ := by simp
  Rel := {fun _ => 0, fun _ => 1}
  Rel_nonempty := ⟨fun _ => 0, by simp⟩
  tags _ _ := 2
  adm n := decide ((n 0).2 = 0 ∧ (n 1).2 = 1)
  μ := 1
  arr_cap := by
    intro j₀ _
    have hsub : (Finset.univ.filter fun es : Fin 1 → Fin 3 =>
        ∃ n : Fin (1 + 1) → Sel 3 1,
          decide ((n 0).2 = 0 ∧ (n 1).2 = 1) = true ∧
          (∀ ℓ : Fin 1, (n (Fin.castAdd 1 ℓ)).1 = es ℓ ∧ (n (Fin.castAdd 1 ℓ)).2 = ⟨0, by omega⟩) ∧
          (∀ ℓ : Fin 1, ∃ ℓ' : Fin 1, es ℓ = j₀ ℓ') ∧
          (∀ k : Fin 1, (∃ ℓ' : Fin 1, (n (Fin.natAdd 1 k)).1 = j₀ ℓ') ∨
            (∃ k' : Fin 1, (n (Fin.natAdd 1 k)).1 = (2 : Fin 3)))) ⊆ {j₀} := by
      intro es hes
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hes ⊢
      obtain ⟨_, _, _, h3, _⟩ := hes
      funext ℓ
      obtain ⟨ℓ', hℓ'⟩ := h3 ℓ
      have h0 : ℓ = 0 := Subsingleton.elim ℓ 0
      have h0' : ℓ' = 0 := Subsingleton.elim ℓ' 0
      rw [h0, h0'] at hℓ'
      rw [h0, hℓ']
    exact (Finset.card_le_card hsub).trans (by simp)
  adm_depths := by
    intro n hn ℓ
    have h0 : ℓ = 0 := Subsingleton.elim ℓ 0
    subst h0
    exact (of_decide_eq_true hn).1

theorem segwitFixture_nontrivial :
    0 < segwitFixture.theta ∧ segwitFixture.alpha < 1 ∧
      (∀ (H : In (Fin 3 × Fin 2) Bool 1 → Bool) (chal : Bool × Bool → Fin 1 → Fin 4)
        (k : (Fin 3 → Fin 3 × Fin 2) × (Fin 3 → Bool)) (m ρ : Bool) (g),
        segwitFixture.segwitSearch H k (chal (m, ρ)) = some g →
        segwitFixture.constructionRaw.verify H chal (segwitFixture.baseScheme.pk k) m ρ g = true) := by
  refine ⟨segwitFixture.theta_pos, ?_, fun H chal k m ρ g hg =>
    segwitFixture.honest_verifies (fun _ _ => Finset.Subset.rfl) (fun j _ => by
      have h0 : (SegWitParams.combineSel j (segwitFixture.tags j) (Fin.castAdd 1 0)).2 = 0 := by
        rw [SegWitParams.combineSel_castAdd]; rfl
      have h1 : (SegWitParams.combineSel j (segwitFixture.tags j) (Fin.natAdd 1 0)).2 = 1 := by
        rw [SegWitParams.combineSel_natAdd]; rfl
      exact decide_eq_true ⟨h0, h1⟩) H chal k m ρ g hg⟩
  unfold SegWitParams.alpha segwitFixture
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, mul_one,
    Nat.cast_one, Nat.cast_ofNat]
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

/-- Tiny concrete `LegacyParams` fixture (`N = 5, k = 3, d = 1`, `I = ![{0}, {1}, {2}]`,
    shared `auxPool = {3, 4}` of size `K = 2`, `t = ![0, 1, 1]`, `auxDepth = ![0, 0, 1]`,
    `m = ![1, 2, 1]`, `C = Fin 4`, `a = 1`, `a_adv = 1`): exercises multi-depth shared-pool
    `aux_selection_fixed`, `m 1 = 2 > 1`, `0 < θ`, `α = 1/64 < 1`, and honest completeness! -/
def legacyFixture : LegacyParams 5 3 1 (Fin 5 × Fin 2) Bool (Fin 2) (Fin 4) where
  hk := by omega
  bucket e b := (e, b)
  bucket_disj _ _ _ _ h := Prod.mk.inj h
  I := ![{0}, {1}, {2}]
  I_nonempty i := by fin_cases i <;> simp
  I_disj i j hne := by fin_cases i <;> fin_cases j <;> simp_all
  auxPool := {3, 4}
  auxPool_disj i := by fin_cases i <;> decide
  t := ![0, 1, 1]
  t_sum_le := by decide
  auxDepth := ![0, 0, 1]
  auxDepth_mono i j hi hj hlt := by fin_cases i <;> fin_cases j <;> simp_all
  A _ x := {⟨x.1.val % 4, Nat.mod_lt _ (by omega)⟩}
  a _ := 1
  a_pos _ := by omega
  A_card _ _ := by simp
  A_disj i e₁ _ e₂ _ h1 h2 hne := by
    exfalso; apply hne
    fin_cases i
    · have ha : e₁ = 0 := Finset.mem_singleton.mp h1
      have hb : e₂ = 0 := Finset.mem_singleton.mp h2
      exact ha.trans hb.symm
    · have ha : e₁ = 1 := Finset.mem_singleton.mp h1
      have hb : e₂ = 1 := Finset.mem_singleton.mp h2
      exact ha.trans hb.symm
    · have ha : e₁ = 2 := Finset.mem_singleton.mp h1
      have hb : e₂ = 2 := Finset.mem_singleton.mp h2
      exact ha.trans hb.symm
  A_adv _ x := {⟨x.1.val % 4, Nat.mod_lt _ (by omega)⟩}
  a_adv _ := 1
  A_adv_card _ _ := by simp

theorem legacyFixture_nontrivial :
    legacyFixture.m 0 = 1 ∧ legacyFixture.m 1 = 2 ∧ legacyFixture.m 2 = 1 ∧
      0 < legacyFixture.theta ∧ legacyFixture.alpha < 1 ∧
      (∀ (H : In (Fin 5 × Fin 2) Bool 1 → Bool) (chal : Bool × Bool → legacyFixture.Chal)
        (k : (Fin 5 → Fin 5 × Fin 2) × (Fin 5 → Bool)) (m ρ : Bool) (g),
        legacyFixture.legacySearch H k (chal (m, ρ)) = some g →
        legacyFixture.constructionRaw.verify H chal (legacyFixture.baseScheme.pk k) m ρ g = true) := by
  refine ⟨by decide, by decide, by decide, legacyFixture.theta_pos, ?_, fun H chal k m ρ g hg =>
    legacyFixture.honest_verifies (fun _ _ => Finset.Subset.rfl) H chal k m ρ g hg⟩
  unfold LegacyParams.alpha legacyFixture
  simp only [Nat.cast_one, Fintype.card_fin, Nat.cast_ofNat, Finset.prod_const, Finset.card_univ]
  have hlt : (1 : ℝ≥0∞) / 4 < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  calc ((1 : ℝ≥0∞) / 4) ^ 3 ≤ (1 : ℝ≥0∞) / 4 := pow_le_of_le_one zero_le hlt.le (by omega)
    _ < 1 := hlt

end SanityFixtures

end Introspection.Script.PQSBInstantiation
