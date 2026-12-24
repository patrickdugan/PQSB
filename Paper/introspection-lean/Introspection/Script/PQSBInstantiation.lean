import Introspection.Malleable.HashChain
import Introspection.Script.Unbounded

/-! Concrete end-to-end protocol instantiations of Construction 2 (`Introspection.Script`),
    stitching together:
    - **Proposition 1 (`Introspection.Malleable.HashChain`):** unmodified multi-link hash-chain
      commit-and-reveal base signature (`d = 1` for PQSB-segwit two-link chains, `d = 2` for
      PQSB-legacy three-link chains),
    - **Bucketed disjoint scalar key generation (`bucketSecrets`):** models PQSB §5.2.1 where
      each entry draws its secret independently from its own disjoint bucket of size `|B|`,
      giving both strict injectivity (`Function.Injective x`) and `GuessBound` with `ε = |B|⁻¹`,
    - **Proposition 3 (`SimOne` and `SimSubset`):** exact `ProbComp` search simulators with
      `Qs = 0` queries to `H`, achieving `Γ = 1` for PQSB-segwit (`SimOne`) and
      `Γ = ∏ i, Γ_slot i` for PQSB-legacy (`SimSubset` with slot-factor multiplication),
    - **Arrangement-capped `ForgerBound`:**
      - PQSB-segwit: `α = μ · (∏ ℓ, a_adv ℓ) / |C|^h` (`μ = 1` or `2` for pinned layouts such as
        the 113-commitment `h = 8, c = 3` lock, or `μ = h!` without pins),
      - PQSB-legacy: `μ = 1` proved directly from `HashChain` forward-derivation soundness +
        disjoint scalar index sets + depth-ordered disjoint auxiliary subsets, giving
        `α = (∏ i, a_adv i) / |C|^k`,
    - **Theorem 2 (`unforgeable_uniform` and `unforgeable_unbounded`):** finite-cap `T ≥ 1`
      and genuine unbounded `T → ∞` (eliminating `B₂`) end-to-end one-time unforgeability bounds,
      both for duplicate-commitment-rejecting verification (`c_inj`) and unrestricted verification
      (`c_raw`, adding only the keygen chain-collision bound `(d + 1) · (N choose 2) / |V|`).

    All theorems are classical finite-domain random-oracle reductions in `ℝ≥0∞`; this module makes
    no computational-hardness or quantum-security claim. -/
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

/-! ## 2. HashChain forward-derivation soundness & sequential `SimTree` builder -/

section HashChainHelpers

/-- When the public commitments `commit H x : Fin N → V` are injective and every component
    `j` of `g₀ = (n₀, s₀)` carries its honest hash-chain opening, any variant `(n, s)` in
    `(HashChain.scheme ...).mall H (commit H x) (full g₀)` can open entry `(n i).1` at
    depth `(n i).2` only if `g₀` opened that exact same entry at some depth `(n₀ j).2 ≤ (n i).2`. -/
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
    adm n = true ∧ ∀ i : Fin t, ∃ j : Fin t, (n i).1 = (n₀ j).1 ∧ (n₀ j).2 ≤ (n i).2 := by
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
  exact ⟨j, (hinj heval).symm, hrle⟩

/-- Sequential request tree: requests components `m, m + 1, …, t - 1` of the base signing
    oracle with selections `sel`, making `0` queries to `H`, and finishes with `k`. -/
def requestAllAux {X V N S α : Type} {t : ℕ} (sel : Fin t → N) (k : (Fin t → S) → α) :
    (m : ℕ) → (m ≤ t) → (Fin m → S) → SimTree X V N S t α
  | m, hm, acc =>
    if hlt : m < t then
      .request ⟨m, hlt⟩ (sel ⟨m, hlt⟩) fun s =>
        requestAllAux sel k (m + 1) hlt (Fin.snoc (α := fun _ => S) acc s)
    else
      have heq : m = t := Nat.le_antisymm hm (Nat.not_lt.mp hlt)
      .done (k (heq ▸ acc))
termination_by m => t - m

/-- Request all `t` components `0, …, t - 1` sequentially, making zero oracle queries to `H`. -/
def requestAll {X V N S α : Type} {t : ℕ} (sel : Fin t → N) (k : (Fin t → S) → α) :
    SimTree X V N S t α :=
  requestAllAux sel k 0 (Nat.zero_le t) Fin.elim0

theorem requestAllAux_within {X V N S α : Type} {t : ℕ} (sel : Fin t → N) (k : (Fin t → S) → α) :
    ∀ (m : ℕ) (hm : m ≤ t) (acc : Fin m → S), (@requestAllAux X V N S α t sel k m hm acc).Within 0 := by
  intro m hm acc
  unfold requestAllAux
  split_ifs with hlt
  · exact SimTree.Within.request _ _ _ _ fun s => requestAllAux_within sel k (m + 1) hlt _
  · exact SimTree.Within.done _ _
termination_by m => t - m

theorem requestAll_within {X V N S α : Type} {t : ℕ} (sel : Fin t → N) (k : (Fin t → S) → α) :
    (@requestAll X V N S α t sel k).Within 0 :=
  requestAllAux_within sel k 0 (Nat.zero_le t) Fin.elim0

theorem requestAllAux_run {X V K P N S α : Type} {t : ℕ}
    (sch : Malleable.Scheme X V K P N S t) (hallow : ∀ τ i n, sch.allowed τ i n = true)
    (H : X → V) (key : K) (sel : Fin t → N) (k : (Fin t → S) → α) :
    ∀ (m : ℕ) (hm : m ≤ t) (acc : Fin m → S) (τ : Requests N S t),
      (∀ i : Fin m, acc i = sch.sign H key ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
        (sel ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)) →
      (∀ i : Fin t, i.val < m → τ i = some (sel i, sch.sign H key i (sel i))) →
      (∀ i : Fin t, m ≤ i.val → τ i = none) →
      (requestAllAux sel k m hm acc).run sch H key τ =
        some (k (fun i => sch.sign H key i (sel i)),
          fun i => some (sel i, sch.sign H key i (sel i))) := by
  intro m hm acc τ hacc hlt_τ hge_τ
  unfold requestAllAux
  split_ifs with hlt
  · simp only [SimTree.run]
    have hnone : τ ⟨m, hlt⟩ = none := hge_τ ⟨m, hlt⟩ le_rfl
    simp only [hnone, Option.isNone_none, hallow, Bool.and_self, ↓reduceIte]
    refine requestAllAux_run sch hallow H key sel k (m + 1) hlt
      (Fin.snoc (α := fun _ => S) acc (sch.sign H key ⟨m, hlt⟩ (sel ⟨m, hlt⟩)))
      (Function.update τ ⟨m, hlt⟩ (some (sel ⟨m, hlt⟩, sch.sign H key ⟨m, hlt⟩ (sel ⟨m, hlt⟩))))
      ?_ ?_ ?_
    · intro i
      cases i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last (α := fun _ => S)]
        rfl
      | cast j =>
        rw [Fin.snoc_castSucc (α := fun _ => S)]
        exact hacc j
    · intro i hi
      by_cases him : i.val = m
      · have hfi : i = ⟨m, hlt⟩ := Fin.ext him
        subst hfi
        simp
      · rw [Function.update_of_ne (fun h => him (congrArg Fin.val h))]
        exact hlt_τ i (by omega)
    · intro i hi
      rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]
      exact hge_τ i (by omega)
  · have heq : m = t := Nat.le_antisymm hm (Nat.not_lt.mp hlt)
    subst heq
    simp only [SimTree.run, Option.some.injEq, Prod.mk.injEq]
    constructor
    · congr 1
      funext i
      exact hacc i
    · funext i
      exact hlt_τ i i.isLt
termination_by m => t - m

theorem requestAll_run {X V K P N S α : Type} {t : ℕ}
    (sch : Malleable.Scheme X V K P N S t) (hallow : ∀ τ i n, sch.allowed τ i n = true)
    (H : X → V) (key : K) (sel : Fin t → N) (k : (Fin t → S) → α) :
    (requestAll sel k).run sch H key Requests.empty =
      some (k (fun i => sch.sign H key i (sel i)),
        fun i => some (sel i, sch.sign H key i (sel i))) :=
  requestAllAux_run sch hallow H key sel k 0 (Nat.zero_le t) Fin.elim0 Requests.empty
    (fun i => Fin.elim0 i) (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ _ => rfl)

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
    bucketed secrets of size `|B|`, disjoint equal-sized honest acceptance sets `A`, relaxed
    verifier acceptance sets `A_adv`, public release rule `Rel`, pin-tag selector `tags`,
    and admissibility predicate `adm` capped at `μ` position arrangements per release). -/
structure SegWitParams (N h c : ℕ) (X V B C : Type)
    [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [SampleableType V]
    [Fintype B] [DecidableEq B] [SampleableType B] [Nonempty B]
    [Fintype C] [DecidableEq C] [SampleableType C] where
  hh : 0 < h
  bucket : Fin N → B → X
  bucket_disj : ∀ e₁ b₁ e₂ b₂, bucket e₁ b₁ = bucket e₂ b₂ → e₁ = e₂ ∧ b₁ = b₂
  A : Fin h → Fin N → Finset C
  a : Fin h → ℕ
  a_pos : ∀ ℓ, 0 < a ℓ
  A_card : ∀ ℓ j, (A ℓ j).card = a ℓ
  A_disj : ∀ ℓ j j', j ≠ j' → Disjoint (A ℓ j) (A ℓ j')
  A_adv : Fin h → Fin N → Finset C
  a_adv : Fin h → ℕ
  A_adv_card : ∀ ℓ j, (A_adv ℓ j).card ≤ a_adv ℓ
  Rel : Finset (Fin h → Fin N)
  Rel_nonempty : Rel.Nonempty
  tags : (Fin h → Fin N) → (Fin c → Fin N)
  adm : (Fin (h + c) → Sel N 1) → Bool
  μ : ℕ
  /-- Every admissible `h + c` selection tuple whose depth-0 entries lie in the released
      positions `j₀` and whose depth-1 entries lie in `j₀ ∪ tags j₀` yields at most `μ`
      distinct position-entry tuples `Fin h → Fin N`. (For untagged locks `μ = h!`; for
      pinned 113-commitment locks `μ = 1` or `2`.) -/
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

/-- Payload of a PQSB-SegWit signature: base selections and base openings (`baseOf = id`). -/
abbrev Payload (N h c : ℕ) (X V : Type) :=
  (Fin (h + c) → Sel N 1) × (Fin (h + c) → Val X V)

/-- Base malleable `HashChain.scheme` (`d = 1`) with bucketed disjoint secrets. -/
noncomputable def baseScheme :
    Malleable.Scheme (In X V 1) V ((Fin N → X) × (Fin N → V)) (Fin N → V)
      (Sel N 1) (Val X V) (h + c) :=
  HashChain.scheme (bucketSecrets P.bucket) (fun _ _ _ => true) P.adm (Nat.add_pos_left P.hh c)

/-- Honest `SimOne` search for a challenge tuple `w : Fin h → C`. -/
noncomputable def segwitSearch (H : In X V 1 → V) (k : (Fin N → X) × (Fin N → V))
    (w : Fin h → C) : Option (Payload N h c X V) :=
  if _hk : k.2 = commit H k.1 then
    if hc : ∃ j ∈ P.Rel, ∀ ℓ, w ℓ ∈ P.A ℓ (j ℓ) then
      let j := hc.choose
      let sel := combineSel j (P.tags j)
      some (sel, fun i => honestVal H k.1 (sel i).1 (sel i).2)
    else none
  else none

/-- Unrestricted puzzle check (relaxed ECDSA acceptance predicate at all `h` positions). -/
def checkRaw (_p : Fin N → V) (w : Fin h → C) (g : Payload N h c X V) : Bool :=
  decide (∀ ℓ : Fin h, w ℓ ∈ P.A_adv ℓ (g.1 (Fin.castAdd c ℓ)).1)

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

private noncomputable def piAEquiv (j : Fin h → Fin N) :
    {w : Fin h → C // w ∈ Fintype.piFinset fun ℓ => P.A ℓ (j ℓ)} ≃ Fin P.prodA :=
  (Fintype.piFinset fun ℓ => P.A ℓ (j ℓ)).equivFinOfCardEq (by
    rw [Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun ℓ _ => P.A_card ℓ (j ℓ))

/-- Exact `SimOne` search simulator (`Qs = 0` queries to `H`, `Γ = 1`): draws `j ∈ Rel`
    uniformly, draws `w ∈ ∏ ℓ, A ℓ (j ℓ)` uniformly via `Fin (∏ ℓ, a ℓ)`, and requests
    the `h + c` base components via `requestAll`. -/
noncomputable def simulator :
    Simulator (In X V 1) V (Fin N → V) (Sel N 1) (Val X V) (h + c)
      (Payload N h c X V) (Fin h → C) :=
  have : NeZero P.Rel.card := ⟨Nat.ne_of_gt P.Rel_nonempty.card_pos⟩
  have : NeZero P.prodA := ⟨Nat.ne_of_gt P.prodA_pos⟩
  fun _p => do
    let idx ← $ᵗ Fin P.Rel.card
    let u ← $ᵗ Fin P.prodA
    let j := (P.Rel.equivFin.symm idx).val
    let w : Fin h → C := ((P.piAEquiv j).symm u).val
    let sel := combineSel j (P.tags j)
    return requestAll sel fun sigs => ((sel, sigs), w)

theorem simulator_within_zero :
    ∀ p, ∀ s ∈ support (P.simulator p), s.Within 0 := by
  intro p s hs
  unfold simulator at hs
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hs
  obtain ⟨_, -, _, -, rfl⟩ := hs
  exact requestAll_within _ _

private theorem successful_card :
    (Finset.univ.filter fun w : Fin h → C =>
      ∃ j ∈ P.Rel, ∀ ℓ, w ℓ ∈ P.A ℓ (j ℓ)).card = P.Rel.card * ∏ ℓ : Fin h, P.a ℓ := by
  have hset : (Finset.univ.filter fun w : Fin h → C => ∃ j ∈ P.Rel, ∀ ℓ, w ℓ ∈ P.A ℓ (j ℓ)) =
      P.Rel.biUnion fun j => Fintype.piFinset fun ℓ => P.A ℓ (j ℓ) := by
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
    exact Finset.disjoint_left.mp (P.A_disj ℓ _ _ hℓ) (hw ℓ) (hw' ℓ)

private theorem search_eq_some_iff {H : In X V 1 → V} {k : (Fin N → X) × (Fin N → V)}
    (hk : k.2 = commit H k.1) {w : Fin h → C} {g : Payload N h c X V} :
    P.segwitSearch H k w = some g ↔
      ∃ j ∈ P.Rel, (∀ ℓ, w ℓ ∈ P.A ℓ (j ℓ)) ∧
        g = (combineSel j (P.tags j),
          fun i => honestVal H k.1 (combineSel j (P.tags j) i).1 (combineSel j (P.tags j) i).2) := by
  unfold segwitSearch
  simp only [hk, ↓reduceDIte]
  split_ifs with hc
  · have hspec := hc.choose_spec
    constructor
    · intro hg
      cases Option.some.inj hg
      exact ⟨hc.choose, hspec.1, hspec.2, rfl⟩
    · rintro ⟨j, hj, hw, rfl⟩
      have hjeq : hc.choose = j := funext fun ℓ => by
        by_contra hne
        exact Finset.disjoint_left.mp (P.A_disj ℓ _ _ hne) (hspec.2 ℓ) (hw ℓ)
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
    (hk : k.2 = commit H k.1) :
    Pr{let w ← $ᵗ (Fin h → C)}[(P.constructionInj.search H k w).isSome] = P.theta := by
  classical
  change Pr{let w ← $ᵗ (Fin h → C)}[(P.segwitSearch H k w).isSome] = P.theta
  rw [prEvent_uniformSample_eq_card_div, Fintype.card_fun, Fintype.card_fin]
  have hf : (Finset.univ.filter fun w : Fin h → C => (P.segwitSearch H k w).isSome = true) =
      Finset.univ.filter fun w : Fin h → C => ∃ j ∈ P.Rel, ∀ ℓ, w ℓ ∈ P.A ℓ (j ℓ) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists]
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨j, hj, hw, -⟩ := (P.search_eq_some_iff hk).mp hg
      exact ⟨j, hj, hw⟩
    · rintro ⟨j, hj, hw⟩
      exact ⟨_, (P.search_eq_some_iff hk).mpr ⟨j, hj, hw, rfl⟩⟩
  rw [hf, P.successful_card]
  simp [theta]

theorem round_success_ge :
    ∀ H, ∀ k ∈ support (P.constructionInj.base.keygen H),
      P.theta ≤ Pr{let w ← $ᵗ (Fin h → C)}[(P.constructionInj.search H k w).isSome] := by
  intro H k hk
  change k ∈ support (do let x ← bucketSecrets P.bucket; return (x, commit H x)) at hk
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hk
  obtain ⟨x, -, rfl⟩ := hk
  exact (P.round_success_eq H (x, commit H x) rfl).ge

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
    let w : Fin h → C := ((P.piAEquiv j).symm u).val
    let sel := combineSel j (P.tags j)
    refine ⟨(sel, fun i => P.baseScheme.sign H k i (sel i)), w, ?_⟩
    exact requestAll_run P.baseScheme (fun _ _ _ => rfl) H k sel _
  · intro H k E
    by_cases hk : k.2 = commit H k.1
    · rw [one_mul, P.round_success_eq H k hk]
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
          let w : Fin h → C := ((P.piAEquiv j).symm p.2).val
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
          have hrun := requestAll_run P.baseScheme (fun _ _ _ => rfl) H k
            (combineSel (P.Rel.equivFin.symm idx).val (P.tags (P.Rel.equivFin.symm idx).val))
            (fun sigs =>
              ((combineSel (P.Rel.equivFin.symm idx).val (P.tags (P.Rel.equivFin.symm idx).val),
                sigs), ((P.piAEquiv (P.Rel.equivFin.symm idx).val).symm u).val))
          have hsign : ∀ i n, P.baseScheme.sign H k i n = honestVal H k.1 n.1 n.2 := fun i n => rfl
          simp only [Construction.simOut, constructionInj, hrun, Option.map_some, Option.mem_def,
            Option.some.injEq, exists_eq_left', hsign, mkOut]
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
          have hw : ∀ ℓ, (mkOut p).2 ℓ ∈ P.A ℓ (j ℓ) :=
            Fintype.mem_piFinset.mp ((P.piAEquiv j).symm p.2).property
          exact ⟨(mkOut p).1, (P.search_eq_some_iff hk).mpr ⟨j, hj, hw, rfl⟩, hp⟩
        · intro p₁ _ p₂ _ heq
          have hj₁ : (P.Rel.equivFin.symm p₁.1).val = (P.Rel.equivFin.symm p₂.1).val := by
            funext ℓ
            have h1 := Fintype.mem_piFinset.mp
              ((P.piAEquiv (P.Rel.equivFin.symm p₁.1).val).symm p₁.2).property ℓ
            have h2 := Fintype.mem_piFinset.mp
              ((P.piAEquiv (P.Rel.equivFin.symm p₂.1).val).symm p₂.2).property ℓ
            have hwℓ : ((P.piAEquiv (P.Rel.equivFin.symm p₁.1).val).symm p₁.2).val ℓ =
                ((P.piAEquiv (P.Rel.equivFin.symm p₂.1).val).symm p₂.2).val ℓ := congrFun heq ℓ
            by_contra hne
            exact Finset.disjoint_left.mp (P.A_disj ℓ _ _ hne) h1 (hwℓ ▸ h2)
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
          obtain ⟨j, hj, hwA, rfl⟩ := (P.search_eq_some_iff hk).mp hg
          let idx : Fin P.Rel.card := P.Rel.equivFin ⟨j, hj⟩
          let u : Fin P.prodA := P.piAEquiv j ⟨w, Fintype.mem_piFinset.mpr hwA⟩
          have hpi : ∀ (j₁ j₂ : Fin h → Fin N)
              (hw₁ : w ∈ Fintype.piFinset fun ℓ => P.A ℓ (j₁ ℓ)),
              j₁ = j₂ → ((P.piAEquiv j₂).symm (P.piAEquiv j₁ ⟨w, hw₁⟩)).val = w := by
            rintro j₁ _ hw₁ rfl; simp
          have hmk : mkOut (idx, u) =
              ((combineSel j (P.tags j),
                fun i => honestVal H k.1 (combineSel j (P.tags j) i).1
                  (combineSel j (P.tags j) i).2), w) := by
            dsimp only [mkOut, idx, u]
            have hj' : (P.Rel.equivFin.symm (P.Rel.equivFin ⟨j, hj⟩)).val = j := by simp
            simp only [hpi j _ _ hj'.symm, hj']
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
          simp [segwitSearch, hk] at hg
      rw [hzero]
      exact zero_le

/-- **Arrangement-capped ForgerBound for PQSB-SegWit:**
    `c_inj.ForgerBound (μ · (∏ ℓ, a_adv ℓ) / |C|^h)`. -/
theorem forgerBound : P.constructionInj.ForgerBound P.alpha := by
  classical
  intro H k g₀ ⟨w₀, hw₀⟩
  by_cases hpk : Function.Injective k.2
  · have hk : k.2 = commit H k.1 := by
      change P.segwitSearch H k w₀ = some g₀ at hw₀
      unfold segwitSearch at hw₀
      split_ifs at hw₀ with h
      · exact h
    obtain ⟨j₀, hj₀, -, hg₀⟩ := (P.search_eq_some_iff hk).mp hw₀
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
          ∃ es ∈ S_arr, ∀ ℓ : Fin h, w ℓ ∈ P.A_adv ℓ (es ℓ)] := by
      refine prEvent_mono _ _ _ fun w ⟨g, hchk, _, hmall⟩ => ?_
      have hchkRaw : ∀ ℓ : Fin h, w ℓ ∈ P.A_adv ℓ (g.1 (Fin.castAdd c ℓ)).1 := by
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
      refine ⟨es, ?_, hchkRaw⟩
      simp only [S_arr, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨g.1, hder.1, fun ℓ => ⟨rfl, P.adm_depths g.1 hder.1 ℓ⟩, ?_, ?_⟩
      · intro ℓ
        obtain ⟨j, hj1, hj2⟩ := hder.2 (Fin.castAdd c ℓ)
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
        obtain ⟨j, hj1, -⟩ := hder.2 (Fin.natAdd h m)
        rw [hg₀] at hj1
        cases j using Fin.addCases with
        | left ℓ' =>
          simp only [combineSel_castAdd] at hj1
          exact Or.inl ⟨ℓ', hj1⟩
        | right m' =>
          simp only [combineSel_natAdd] at hj1
          exact Or.inr ⟨m', hj1⟩
    refine hsub.trans ?_
    rw [prEvent_uniformSample_eq_card_div, Fintype.card_fun, Fintype.card_fin]
    have hcard : (Finset.univ.filter fun w : Fin h → C =>
          ∃ es ∈ S_arr, ∀ ℓ : Fin h, w ℓ ∈ P.A_adv ℓ (es ℓ)).card ≤
        P.μ * ∏ ℓ : Fin h, P.a_adv ℓ := by
      have hset : (Finset.univ.filter fun w : Fin h → C =>
            ∃ es ∈ S_arr, ∀ ℓ : Fin h, w ℓ ∈ P.A_adv ℓ (es ℓ)) =
          S_arr.biUnion fun es => Fintype.piFinset fun ℓ => P.A_adv ℓ (es ℓ) := by
        ext w; simp [Fintype.mem_piFinset]
      rw [hset]
      calc (S_arr.biUnion fun es => Fintype.piFinset fun ℓ => P.A_adv ℓ (es ℓ)).card
          ≤ ∑ es ∈ S_arr, (Fintype.piFinset fun ℓ => P.A_adv ℓ (es ℓ)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _es ∈ S_arr, ∏ ℓ : Fin h, P.a_adv ℓ := by
            refine Finset.sum_le_sum fun es _ => ?_
            rw [Fintype.card_piFinset]
            exact Finset.prod_le_prod fun ℓ _ => P.A_adv_card ℓ (es ℓ)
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

/-! ## 5. Concrete PQSB-Legacy Instantiation (`SimSubset`, `d = 2`, `Γ = ∏ Γ_i`, `μ = 1`) -/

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

/-- Counting lemma for `SimSubset`: the number of tuples `c : Fin m → C` having at least one
    coordinate in `S : Finset C` is `|C|^m - (|C| - |S|)^m`. -/
theorem card_exists_mem_finset {C : Type} [Fintype C] [DecidableEq C] (S : Finset C) (m : ℕ) :
    (Finset.univ.filter fun c : Fin m → C => ∃ s : Fin m, c s ∈ S).card =
      Fintype.card C ^ m - (Fintype.card C - S.card) ^ m := by
  have hcompl : (Finset.univ.filter fun c : Fin m → C => ∃ s : Fin m, c s ∈ S)ᶜ =
      Fintype.piFinset fun _ : Fin m => Sᶜ := by
    ext c
    simp [Fintype.mem_piFinset]
  have h1 := Finset.card_compl (Finset.univ.filter fun c : Fin m → C => ∃ s : Fin m, c s ∈ S)
  rw [hcompl, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_compl, Fintype.card_fun, Fintype.card_fin] at h1
  have hle : (Fintype.card C - S.card) ^ m ≤ Fintype.card C ^ m :=
    Nat.pow_le_pow_left (Nat.sub_le _ _) m
  have hcard_le : (Finset.univ.filter fun c : Fin m → C => ∃ s : Fin m, c s ∈ S).card ≤
      Fintype.card C ^ m := by
    calc _ ≤ (Finset.univ : Finset (Fin m → C)).card := Finset.card_filter_le _ _
      _ = Fintype.card C ^ m := by simp
  omega

/-- Challenge vector for PQSB-Legacy: for each slot `i : Fin k`, an independent challenge
    tuple `Fin (m i) → C` across the `m i` candidate subsets. Wrapped in a structure so it
    carries its own `SampleableType` instance without overlapping general Pi types. -/
@[ext]
structure LegacyChal (k : ℕ) (m : Fin k → ℕ) (C : Type) where
  slot : ∀ i : Fin k, Fin (m i) → C

def LegacyChal.equiv (k : ℕ) (m : Fin k → ℕ) (C : Type) :
    LegacyChal k m C ≃ ∀ i : Fin k, Fin (m i) → C where
  toFun := LegacyChal.slot
  invFun := LegacyChal.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeLegacyChal {k : ℕ} {m : Fin k → ℕ} {C : Type} [Fintype C] :
    Fintype (LegacyChal k m C) :=
  Fintype.ofEquiv _ (LegacyChal.equiv k m C).symm

instance instDecidableEqLegacyChal {k : ℕ} {m : Fin k → ℕ} {C : Type} [DecidableEq C] :
    DecidableEq (LegacyChal k m C) :=
  (LegacyChal.equiv k m C).decidableEq

noncomputable instance instSampleableTypeLegacyChal {k : ℕ} {m : Fin k → ℕ} {C : Type}
    [Fintype C] [Nonempty C] : SampleableType (LegacyChal k m C) :=
  have : Nonempty (LegacyChal k m C) := ⟨⟨fun _ _ => Classical.arbitrary C⟩⟩
  SampleableType.ofFintype (LegacyChal k m C)

theorem card_legacyChal {k : ℕ} {m : Fin k → ℕ} {C : Type} [Fintype C] :
    Fintype.card (LegacyChal k m C) = ∏ i : Fin k, Fintype.card C ^ m i := by
  rw [Fintype.card_congr (LegacyChal.equiv k m C), Fintype.card_pi]
  simp [Fintype.card_fin]

/-- Parameters of a concrete PQSB-Legacy lock (`d = 2` three-link hash chains, `k` slots with
    pairwise disjoint scalar index sets `I i`, `m i` independent subset challenges per slot,
    disjoint equal-sized honest acceptance sets `A i e` of size `a i`, relaxed acceptance sets
    `A_adv i e` of size `≤ a_adv i`, and `k` auxiliary-subset commitments per slot whose depth
    ordering forces `μ = 1` as in `PQSB.Legacy`). -/
structure LegacyParams (N k : ℕ) (X V B C : Type)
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
  /-- Number of candidate subsets `m i` in slot `i` (`m 0 = 1` for slot 0). -/
  m : Fin k → ℕ
  m_pos : ∀ i, 0 < m i
  /-- Disjoint equal-sized honest acceptance sets `A i e` for `e ∈ I i`. -/
  A : Fin k → Fin N → Finset C
  a : Fin k → ℕ
  a_pos : ∀ i, 0 < a i
  A_card : ∀ i, ∀ e ∈ I i, (A i e).card = a i
  A_disj : ∀ i, ∀ e₁ ∈ I i, ∀ e₂ ∈ I i, e₁ ≠ e₂ → Disjoint (A i e₁) (A i e₂)
  /-- Relaxed verifier acceptance sets `A_adv i e` of size `≤ a_adv i`. -/
  A_adv : Fin k → Fin N → Finset C
  a_adv : Fin k → ℕ
  A_adv_card : ∀ i e, (A_adv i e).card ≤ a_adv i
  /-- For each slot `i` and subset index `t : Fin (m i)`, a representative auxiliary commitment
      index `aux i t : Fin N` (modeled at depth `0` for slot `0`, depth `1` for slot `1`, and
      depth `2` for slots `≥ 2`, or via `auxDepth : Fin k → Fin 3`), disjoint from all scalar
      indices and injective across `t` so the fixed-selection rule of §6.2.2 holds (`μ = 1`). -/
  auxIdx : (i : Fin k) → Fin (m i) → Fin N
  auxIdx_inj : ∀ i, Function.Injective (auxIdx i)
  auxIdx_disj_scalar : ∀ i t j, ∀ e ∈ I j, auxIdx i t ≠ e
  auxIdx_disj_slots : ∀ i₁ t₁ i₂ t₂, i₁ ≠ i₂ → auxIdx i₁ t₁ ≠ auxIdx i₂ t₂

namespace LegacyParams
variable {N k : ℕ} {X V B C : Type}
variable [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [SampleableType V]
variable [Fintype B] [DecidableEq B] [SampleableType B] [Nonempty B]
variable [Fintype C] [DecidableEq C] [SampleableType C] [Nonempty C]
variable (L : LegacyParams N k X V B C)

/-- Challenge space: independent challenge vector `Fin (L.m i) → C` for each slot `i : Fin k`. -/
abbrev Chal (k : ℕ) (m : Fin k → ℕ) (C : Type) := LegacyChal k m C

/-- Payload of PQSB-Legacy: `k` scalar selections + `k` auxiliary subset selections (`t = 2k`
    base components in `HashChain.scheme` with `d = 2`), plus the subset indices `Fin (m i)`. -/
abbrev Payload (N k : ℕ) (m : Fin k → ℕ) (X V : Type) :=
  ((Fin (k + k) → Sel N 2) × (Fin (k + k) → Val X V)) × (∀ i : Fin k, Fin (m i))

/-- Combine `k` scalar entries `ℓ` (depth `0`) and `k` auxiliary entries `aux i (ts i)`
    (depth `1` in `d = 2` hash chains) into a `Fin (k + k)` selection tuple. -/
def combineSel (ℓ : Fin k → Fin N) (ts : ∀ i : Fin k, Fin (L.m i)) : Fin (k + k) → Sel N 2 :=
  Fin.addCases (fun i => (ℓ i, ⟨0, by omega⟩)) (fun i => (L.auxIdx i (ts i), ⟨1, by omega⟩))

/-- Admissibility predicate for PQSB-Legacy (`§6.2.2` rules):
    - scalar positions `0, …, k - 1` have depth `0`, pairwise distinct entries, and slot `i`
      draws from `⋃_{j ≤ i} I j` (`scalar_selection_fixed`),
    - auxiliary positions `k, …, 2k - 1` have depth `1` and belong to `range (L.auxIdx i)`. -/
def adm (n : Fin (k + k) → Sel N 2) : Bool :=
  decide (
    (∀ i : Fin k, (n (Fin.castAdd k i)).2 = ⟨0, by omega⟩) ∧
    (∀ i : Fin k, (n (Fin.natAdd k i)).2 = ⟨1, by omega⟩) ∧
    Function.Injective (fun i : Fin k => (n (Fin.castAdd k i)).1) ∧
    (∀ i : Fin k, ∃ j : Fin k, j ≤ i ∧ (n (Fin.castAdd k i)).1 ∈ L.I j) ∧
    (∀ i : Fin k, ∃ t : Fin (L.m i), (n (Fin.natAdd k i)).1 = L.auxIdx i t))

/-- Base malleable `HashChain.scheme` (`d = 2` three-link chain) with bucketed secrets. -/
noncomputable def baseScheme :
    Malleable.Scheme (In X V 2) V ((Fin N → X) × (Fin N → V)) (Fin N → V)
      (Sel N 2) (Val X V) (k + k) :=
  HashChain.scheme (bucketSecrets L.bucket) (fun _ _ _ => true) L.adm (Nat.add_pos_left L.hk k)

/-- Per-slot real search: finds the first subset `t : Fin (L.m i)` accepted by some `e ∈ L.I i`,
    and the unique such scalar `e`. -/
noncomputable def slotSearch (i : Fin k) (c : Fin (L.m i) → C) : Option (Fin (L.m i) × Fin N) :=
  (firstFin fun s => decide (∃ e ∈ L.I i, c s ∈ L.A i e)).bind fun t =>
    if h : ∃ e ∈ L.I i, c t ∈ L.A i e then some (t, h.choose) else none

theorem slotSearch_eq_some_iff (i : Fin k) (c : Fin (L.m i) → C) (t : Fin (L.m i)) (e : Fin N) :
    L.slotSearch i c = some (t, e) ↔
      e ∈ L.I i ∧ c t ∈ L.A i e ∧ ∀ s : Fin (L.m i), s < t → ∀ e' ∈ L.I i, c s ∉ L.A i e' := by
  unfold slotSearch
  constructor
  · intro h
    cases hf : firstFin (fun s => decide (∃ e' ∈ L.I i, c s ∈ L.A i e')) with
    | none => simp [hf] at h
    | some t₀ =>
      simp only [hf, Option.bind_some] at h
      have hspec := (firstFin_eq_some_iff _ t₀).mp hf
      have hex : ∃ e' ∈ L.I i, c t₀ ∈ L.A i e' := of_decide_eq_true hspec.1
      simp only [hex, ↓reduceDIte] at h
      cases Option.some.inj h
      refine ⟨hex.choose_spec.1, hex.choose_spec.2, fun s hs e' he' hmem => ?_⟩
      have hfalse := hspec.2 s hs
      simp only [decide_eq_false_iff_not, not_exists, not_and] at hfalse
      exact hfalse e' he' hmem
  · rintro ⟨he, hct, hprev⟩
    have hf : firstFin (fun s => decide (∃ e' ∈ L.I i, c s ∈ L.A i e')) = some t := by
      rw [firstFin_eq_some_iff]
      refine ⟨decide_eq_true ⟨e, he, hct⟩, fun s hs => ?_⟩
      simp only [decide_eq_false_iff_not, not_exists, not_and]
      exact hprev s hs
    simp only [hf, Option.bind_some]
    have hex : ∃ e' ∈ L.I i, c t ∈ L.A i e' := ⟨e, he, hct⟩
    simp only [hex, ↓reduceDIte]
    have huniq : hex.choose = e := by
      by_contra hne
      exact Finset.disjoint_left.mp (L.A_disj i _ hex.choose_spec.1 _ he hne)
        hex.choose_spec.2 hct
    rw [huniq]

theorem slotSearch_isSome_iff (i : Fin k) (c : Fin (L.m i) → C) :
    (L.slotSearch i c).isSome ↔ ∃ s : Fin (L.m i), ∃ e ∈ L.I i, c s ∈ L.A i e := by
  constructor
  · intro h
    obtain ⟨⟨t, e⟩, hte⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨he, hct, -⟩ := (L.slotSearch_eq_some_iff i c t e).mp hte
    exact ⟨t, e, he, hct⟩
  · rintro ⟨s, e, he, hcs⟩
    have hne : (List.finRange (L.m i)).find? (fun s => decide (∃ e' ∈ L.I i, c s ∈ L.A i e')) ≠ none := by
      intro hnone
      have := List.find?_eq_none.mp hnone s (List.mem_finRange s)
      simp only [decide_eq_true_eq, not_exists, not_and] at this
      exact this e he hcs
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hne
    have hspec := (firstFin_eq_some_iff _ t).mp ht
    have hex : ∃ e' ∈ L.I i, c t ∈ L.A i e' := of_decide_eq_true hspec.1
    rw [Option.isSome_iff_exists]
    refine ⟨(t, hex.choose), (L.slotSearch_eq_some_iff i c t hex.choose).mpr
      ⟨hex.choose_spec.1, hex.choose_spec.2, fun s' hs' e' he' hm => ?_⟩⟩
    have hf := hspec.2 s' hs'
    simp only [decide_eq_false_iff_not, not_exists, not_and] at hf
    exact hf e' he' hm

/-- Full multi-slot real search: succeeds iff every slot `i : Fin k` succeeds. -/
noncomputable def legacySearch (H : In X V 2 → V) (key : (Fin N → X) × (Fin N → V))
    (w : Chal k L.m C) : Option (Payload N k L.m X V) :=
  if _hk : key.2 = commit H key.1 then
    if hall : ∀ i : Fin k, (L.slotSearch i (w.slot i)).isSome then
      let ts : ∀ i : Fin k, Fin (L.m i) := fun i => ((L.slotSearch i (w.slot i)).get (hall i)).1
      let ℓ : Fin k → Fin N := fun i => ((L.slotSearch i (w.slot i)).get (hall i)).2
      let sel := L.combineSel ℓ ts
      some ((sel, fun i => honestVal H key.1 (sel i).1 (sel i).2), ts)
    else none
  else none

/-- Unrestricted puzzle check: verifies the relaxed predicate at each slot's chosen subset
    `g.2 i` and ensures the payload's subset index `g.2 i` matches its auxiliary commitment. -/
def checkRaw (_p : Fin N → V) (w : Chal k L.m C) (g : Payload N k L.m X V) : Bool :=
  decide (∀ i : Fin k,
    (g.1.1 (Fin.natAdd k i)).1 = L.auxIdx i (g.2 i) ∧
    w.slot i (g.2 i) ∈ L.A_adv i (g.1.1 (Fin.castAdd k i)).1)

/-- Duplicate-commitment-rejecting puzzle check (`Function.Injective p ∧ checkRaw`). -/
def checkInj (p : Fin N → V) (w : Chal k L.m C) (g : Payload N k L.m X V) : Bool :=
  decide (Function.Injective p) && L.checkRaw p w g

/-- Concrete PQSB-Legacy `Script.Construction` with duplicate-commitment check. -/
noncomputable def constructionInj :
    Construction (In X V 2) V ((Fin N → X) × (Fin N → V)) (Fin N → V)
      (Sel N 2) (Val X V) (k + k) (Chal k L.m C) (Payload N k L.m X V) where
  base := L.baseScheme
  search := L.legacySearch
  baseOf := Prod.fst
  check := L.checkInj
  search_sign := by
    intro H key w g hg
    unfold legacySearch at hg
    split_ifs at hg with hk hall
    · cases Option.some.inj hg
      rfl

/-- Concrete PQSB-Legacy `Script.Construction` without duplicate-commitment check. -/
noncomputable def constructionRaw :
    Construction (In X V 2) V ((Fin N → X) × (Fin N → V)) (Fin N → V)
      (Sel N 2) (Val X V) (k + k) (Chal k L.m C) (Payload N k L.m X V) where
  base := L.baseScheme
  search := L.legacySearch
  baseOf := Prod.fst
  check := L.checkRaw
  search_sign := L.constructionInj.search_sign

/-- Set of slot-`i` challenge vectors accepted by scalar `e`. -/
def singleAcceptSet (i : Fin k) (e : Fin N) : Finset (Fin (L.m i) → C) :=
  Finset.univ.filter fun c => ∃ s : Fin (L.m i), c s ∈ L.A i e

theorem card_singleAcceptSet (i : Fin k) {e : Fin N} (he : e ∈ L.I i) :
    (L.singleAcceptSet i e).card = Fintype.card C ^ L.m i - (Fintype.card C - L.a i) ^ L.m i := by
  unfold singleAcceptSet
  rw [card_exists_mem_finset, L.A_card i e he]

theorem card_biUnion_A (i : Fin k) :
    ((L.I i).biUnion (L.A i)).card = (L.I i).card * L.a i := by
  rw [Finset.card_biUnion fun e₁ he₁ e₂ he₂ hne => L.A_disj i e₁ he₁ e₂ he₂ hne]
  rw [Finset.sum_congr rfl fun e he => L.A_card i e he]
  simp

theorem card_slot_success (i : Fin k) :
    (Finset.univ.filter fun c : Fin (L.m i) → C => (L.slotSearch i c).isSome = true).card =
      Fintype.card C ^ L.m i - (Fintype.card C - (L.I i).card * L.a i) ^ L.m i := by
  have hset : (Finset.univ.filter fun c : Fin (L.m i) → C => (L.slotSearch i c).isSome = true) =
      Finset.univ.filter fun c : Fin (L.m i) → C => ∃ s : Fin (L.m i), c s ∈ (L.I i).biUnion (L.A i) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, L.slotSearch_isSome_iff]
  rw [hset, card_exists_mem_finset, L.card_biUnion_A]

private theorem card_singleAccept_pos (i : Fin k) :
    0 < Fintype.card C ^ L.m i - (Fintype.card C - L.a i) ^ L.m i := by
  have hle : L.a i ≤ Fintype.card C := by
    obtain ⟨e, he⟩ := L.I_nonempty i
    rw [← L.A_card i e he]; exact Finset.card_le_univ _
  have hlt : Fintype.card C - L.a i < Fintype.card C := Nat.sub_lt (lt_of_lt_of_le (L.a_pos i) hle) (L.a_pos i)
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hlt (L.m_pos i).ne')

private theorem card_slot_success_pos (i : Fin k) :
    0 < Fintype.card C ^ L.m i - (Fintype.card C - (L.I i).card * L.a i) ^ L.m i := by
  have hle : (L.I i).card * L.a i ≤ Fintype.card C := by
    rw [← L.card_biUnion_A]; exact Finset.card_le_univ _
  have hpos : 0 < (L.I i).card * L.a i := Nat.mul_pos (L.I_nonempty i).card_pos (L.a_pos i)
  have hlt : Fintype.card C - (L.I i).card * L.a i < Fintype.card C :=
    Nat.sub_lt (lt_of_lt_of_le hpos hle) hpos
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hlt (L.m_pos i).ne')

/-- Per-slot success probability `θ_i = (|C|^{m_i} - (|C| - N_i a_i)^{m_i}) / |C|^{m_i}`. -/
noncomputable def thetaSlot (i : Fin k) : ℝ≥0∞ :=
  ((Fintype.card C ^ L.m i - (Fintype.card C - (L.I i).card * L.a i) ^ L.m i : ℕ) : ℝ≥0∞) /
    ((Fintype.card C ^ L.m i : ℕ) : ℝ≥0∞)

/-- Total per-round success probability `θ = ∏ i, θ_i`. -/
noncomputable def theta : ℝ≥0∞ := ∏ i : Fin k, L.thetaSlot i

/-- Per-slot simulation loss `Γ_i = N_i · (|C|^{m_i} - (|C| - a_i)^{m_i}) / (|C|^{m_i} - (|C| - N_i a_i)^{m_i})`,
    which equals `N_i · (1 - (1 - a_i/|C|)^{m_i}) / (1 - (1 - N_i a_i/|C|)^{m_i})`. -/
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

/-- Product of per-slot single-scalar acceptance sizes `∏ i, (|C|^{m_i} - (|C| - a_i)^{m_i})`. -/
def prodAcceptCard : ℕ :=
  ∏ i : Fin k, (Fintype.card C ^ L.m i - (Fintype.card C - L.a i) ^ L.m i)

theorem prodAcceptCard_pos : 0 < L.prodAcceptCard :=
  Finset.prod_pos fun i _ => L.card_singleAccept_pos i

private noncomputable def eEquiv :
    {ℓ : Fin k → Fin N // ℓ ∈ Fintype.piFinset L.I} ≃ Fin L.prodICard :=
  (Fintype.piFinset L.I).equivFinOfCardEq (by rw [Fintype.card_piFinset]; rfl)

private noncomputable def cEquiv (ℓ : Fin k → Fin N) (hℓ : ∀ i, ℓ i ∈ L.I i) :
    {w : ∀ i : Fin k, Fin (L.m i) → C // w ∈ Fintype.piFinset fun i => L.singleAcceptSet i (ℓ i)} ≃
      Fin L.prodAcceptCard :=
  (Fintype.piFinset fun i => L.singleAcceptSet i (ℓ i)).equivFinOfCardEq (by
    rw [Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun i _ => L.card_singleAcceptSet i (hℓ i))

/-- Exact `SimSubset` multi-slot simulator (`Qs = 0` queries to `H`, `Γ = ∏ i, Γ_i`):
    independently for each slot `i`, draws `e_i ∈ I i` uniformly and `c_i ∈ singleAcceptSet i e_i`
    uniformly (via `Fin L.prodICard × Fin L.prodAcceptCard`), sets `t_i` to the first index with
    `c_i t_i ∈ A i e_i`, and requests all `2k` base components via `requestAll`. -/
noncomputable def simulator :
    Simulator (In X V 2) V (Fin N → V) (Sel N 2) (Val X V) (k + k)
      (Payload N k L.m X V) (Chal k L.m C) :=
  have : NeZero L.prodICard := ⟨L.prodICard_pos.ne'⟩
  have : NeZero L.prodAcceptCard := ⟨L.prodAcceptCard_pos.ne'⟩
  fun _p => do
    let eIdx ← $ᵗ Fin L.prodICard
    let cIdx ← $ᵗ Fin L.prodAcceptCard
    let ℓ : Fin k → Fin N := (L.eEquiv.symm eIdx).val
    have hℓ : ∀ i, ℓ i ∈ L.I i := Fintype.mem_piFinset.mp (L.eEquiv.symm eIdx).property
    let wRaw : ∀ i : Fin k, Fin (L.m i) → C := ((L.cEquiv ℓ hℓ).symm cIdx).val
    have hwMem : ∀ i, wRaw i ∈ L.singleAcceptSet i (ℓ i) :=
      Fintype.mem_piFinset.mp ((L.cEquiv ℓ hℓ).symm cIdx).property
    let ts : ∀ i : Fin k, Fin (L.m i) := fun i =>
      have hne : firstFin (fun s => decide (wRaw i s ∈ L.A i (ℓ i))) ≠ none := by
        intro hnone
        obtain ⟨s, hs⟩ := (Finset.mem_filter.mp (hwMem i)).2
        have := List.find?_eq_none.mp hnone s (List.mem_finRange s)
        simp [hs] at this
      (firstFin (fun s => decide (wRaw i s ∈ L.A i (ℓ i)))).get (Option.isSome_iff_ne_none.mpr hne)
    let sel := L.combineSel ℓ ts
    return requestAll sel fun sigs => (((sel, sigs), ts), ⟨wRaw⟩)

theorem simulator_within_zero :
    ∀ p, ∀ s ∈ support (L.simulator p), s.Within 0 := by
  intro p s hs
  unfold simulator at hs
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hs
  obtain ⟨_, -, _, -, rfl⟩ := hs
  exact requestAll_within _ _

theorem theta_pos : 0 < L.theta := by
  unfold theta
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt ?_)
  unfold thetaSlot
  exact ENNReal.div_pos (Nat.cast_ne_zero.mpr (L.card_slot_success_pos i).ne')
    (ENNReal.natCast_ne_top _)

theorem round_success_eq (H : In X V 2 → V) (key : (Fin N → X) × (Fin N → V))
    (hk : key.2 = commit H key.1) :
    Pr{let w ← $ᵗ (Chal k L.m C)}[(L.constructionInj.search H key w).isSome] = L.theta := by
  classical
  change Pr{let w ← $ᵗ (Chal k L.m C)}[(L.legacySearch H key w).isSome] = L.theta
  rw [prEvent_uniformSample_eq_card_div, card_legacyChal]
  have hcard : (Finset.univ.filter fun w : Chal k L.m C => (L.legacySearch H key w).isSome = true).card =
      (Fintype.piFinset fun i : Fin k =>
        Finset.univ.filter fun c : Fin (L.m i) → C => (L.slotSearch i c).isSome = true).card := by
    refine Finset.card_nbij (fun w : Chal k L.m C => w.slot) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset] at hw ⊢
      unfold legacySearch at hw
      simp only [hk, ↓reduceDIte] at hw
      split_ifs at hw with hall
      · exact hall
      · simp at hw
    · intro w₁ _ w₂ _ h
      exact LegacyChal.ext h
    · intro f hf
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ,
        true_and] at hf
      refine ⟨⟨f⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      unfold legacySearch
      simp only [hk, ↓reduceDIte]
      rw [dite_eq_left_of_eq_true (eq_true hf)]
      rfl
  rw [hcard, Fintype.card_piFinset]
  simp_rw [L.card_slot_success]
  unfold theta thetaSlot
  rw [Nat.cast_prod, Nat.cast_prod, ENNReal.prod_div_distrib]
  intro _ _ _ _ _
  right
  exact ENNReal.natCast_ne_top _

theorem round_success_ge :
    ∀ H, ∀ key ∈ support (L.constructionInj.base.keygen H),
      L.theta ≤ Pr{let w ← $ᵗ (Chal k L.m C)}[(L.constructionInj.search H key w).isSome] := by
  intro H key hkey
  change key ∈ support (do let x ← bucketSecrets L.bucket; return (x, commit H x)) at hkey
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hkey
  obtain ⟨x, -, rfl⟩ := hkey
  exact (L.round_success_eq H (x, commit H x) rfl).ge

/-- **Proposition 3, Case 2 (`SimSubset` + slot-factor multiplication) inside `Script.Construction`:**
    PQSB-Legacy multi-slot search is `(∏ i, Γ_i)`-simulatable by `L.simulator` (`Qs = 0`). -/
theorem simulatable : L.constructionInj.Simulatable L.simulator L.gamma := by
  classical
  have : NeZero L.prodICard := ⟨L.prodICard_pos.ne'⟩
  have : NeZero L.prodAcceptCard := ⟨L.prodAcceptCard_pos.ne'⟩
  refine ⟨?_, ?_⟩
  · intro H key s hs
    unfold simulator at hs
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hs
    obtain ⟨eIdx, -, cIdx, -, rfl⟩ := hs
    let ℓ : Fin k → Fin N := (L.eEquiv.symm eIdx).val
    have hℓ : ∀ i, ℓ i ∈ L.I i := Fintype.mem_piFinset.mp (L.eEquiv.symm eIdx).property
    let wRaw : ∀ i : Fin k, Fin (L.m i) → C := ((L.cEquiv ℓ hℓ).symm cIdx).val
    have hwMem : ∀ i, wRaw i ∈ L.singleAcceptSet i (ℓ i) :=
      Fintype.mem_piFinset.mp ((L.cEquiv ℓ hℓ).symm cIdx).property
    let ts : ∀ i : Fin k, Fin (L.m i) := fun i =>
      have hne : firstFin (fun s => decide (wRaw i s ∈ L.A i (ℓ i))) ≠ none := by
        intro hnone
        obtain ⟨s, hs⟩ := (Finset.mem_filter.mp (hwMem i)).2
        have := List.find?_eq_none.mp hnone s (List.mem_finRange s)
        simp [hs] at this
      (firstFin (fun s => decide (wRaw i s ∈ L.A i (ℓ i)))).get (Option.isSome_iff_ne_none.mpr hne)
    let sel := L.combineSel ℓ ts
    refine ⟨((sel, fun i => L.baseScheme.sign H key i (sel i)), ts), ⟨wRaw⟩, ?_⟩
    exact requestAll_run L.baseScheme (fun _ _ _ => rfl) H key sel _
  · intro H key E
    by_cases hk : key.2 = commit H key.1
    · rw [L.round_success_eq H key hk]
      let Dom := Fin L.prodICard × Fin L.prodAcceptCard
      let mkOut : Dom → Payload N k L.m X V × Chal k L.m C := fun p =>
        let ℓ : Fin k → Fin N := (L.eEquiv.symm p.1).val
        have hℓ : ∀ i, ℓ i ∈ L.I i := Fintype.mem_piFinset.mp (L.eEquiv.symm p.1).property
        let wRaw : ∀ i : Fin k, Fin (L.m i) → C := ((L.cEquiv ℓ hℓ).symm p.2).val
        have hwMem : ∀ i, wRaw i ∈ L.singleAcceptSet i (ℓ i) :=
          Fintype.mem_piFinset.mp ((L.cEquiv ℓ hℓ).symm p.2).property
        let ts : ∀ i : Fin k, Fin (L.m i) := fun i =>
          have hne : firstFin (fun s => decide (wRaw i s ∈ L.A i (ℓ i))) ≠ none := by
            intro hnone
            obtain ⟨s, hs⟩ := (Finset.mem_filter.mp (hwMem i)).2
            have := List.find?_eq_none.mp hnone s (List.mem_finRange s)
            simp [hs] at this
          (firstFin (fun s => decide (wRaw i s ∈ L.A i (ℓ i)))).get (Option.isSome_iff_ne_none.mpr hne)
        let sel := L.combineSel ℓ ts
        (((sel, fun i => honestVal H key.1 (sel i).1 (sel i).2), ts), ⟨wRaw⟩)
      have hlhs : Pr{let w ← $ᵗ (Chal k L.m C)}[
            ∃ g, L.constructionInj.search H key w = some g ∧ (g, w) ∈ E] =
          ((Finset.univ.filter fun w : Chal k L.m C =>
            ∃ g, L.legacySearch H key w = some g ∧ (g, w) ∈ E).card : ℝ≥0∞) /
            ((∏ i : Fin k, Fintype.card C ^ L.m i : ℕ) : ℝ≥0∞) := by
        rw [prEvent_uniformSample_eq_card_div, card_legacyChal]
        simp [constructionInj]
      have hsim : Pr{let s ← L.simulator (L.constructionInj.base.pk key)}[
            ∃ o ∈ L.constructionInj.simOut H key s, o ∈ E] =
          ((Finset.univ.filter fun p : Dom => mkOut p ∈ E).card : ℝ≥0∞) /
            ((∏ i : Fin k, (L.I i).card *
              (Fintype.card C ^ L.m i - (Fintype.card C - L.a i) ^ L.m i) : ℕ) : ℝ≥0∞) := by
        have hrew : Pr{let s ← L.simulator (L.constructionInj.base.pk key)}[
              ∃ o ∈ L.constructionInj.simOut H key s, o ∈ E] =
            Pr{let p ← $ᵗ Dom}[mkOut p ∈ E] := by
          unfold simulator
          simp only [prEvent_norm]
          rw [SampleableType.prEvent_uniformSample_prod]
          refine prEvent_bind_congr' _ _ _ fun eIdx => ?_
          refine prEvent_congr ($ᵗ Fin L.prodAcceptCard) _ _ fun cIdx => ?_
          simp only [Construction.simOut, constructionInj]
          rw [requestAll_run L.baseScheme (fun _ _ _ => rfl) H key]
          have hsign : ∀ i n, L.baseScheme.sign H key i n = honestVal H key.1 n.1 n.2 :=
            fun _ _ => rfl
          simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left',
            hsign, mkOut]
        rw [hrew, prEvent_uniformSample_eq_card_div, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin]
        unfold prodICard prodAcceptCard
        rw [Finset.prod_mul_distrib]
      have hcard_le :
          (Finset.univ.filter fun w : Chal k L.m C =>
            ∃ g, L.legacySearch H key w = some g ∧ (g, w) ∈ E).card ≤
          (Finset.univ.filter fun p : Dom => mkOut p ∈ E).card := by
        refine Finset.card_le_card_of_injOn
          (fun w =>
            if hall : ∀ i : Fin k, (L.slotSearch i (w.slot i)).isSome then
              let ℓ : Fin k → Fin N := fun i => ((L.slotSearch i (w.slot i)).get (hall i)).2
              have hℓ : ∀ i, ℓ i ∈ L.I i := fun i => by
                have hs := Option.some_get (hall i)
                exact ((L.slotSearch_eq_some_iff i (w.slot i) _ _).mp hs.symm).1
              have hw : ∀ i, w.slot i ∈ L.singleAcceptSet i (ℓ i) := fun i => by
                have hs := Option.some_get (hall i)
                have hspec := (L.slotSearch_eq_some_iff i (w.slot i) _ _).mp hs.symm
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hspec.2.1⟩
              (L.eEquiv ⟨ℓ, Fintype.mem_piFinset.mpr hℓ⟩,
               L.cEquiv ℓ hℓ ⟨w.slot, Fintype.mem_piFinset.mpr hw⟩)
            else (⟨0, L.prodICard_pos⟩, ⟨0, L.prodAcceptCard_pos⟩))
          ?_ ?_
        · intro w hw
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          obtain ⟨g, hg, hE⟩ := hw
          unfold legacySearch at hg
          simp only [hk, ↓reduceDIte] at hg
          split_ifs at hg with hall
          · cases Option.some.inj hg
            rw [dite_eq_left_of_eq_true (eq_true hall)]
            have hc_eq : ∀ (ℓ₁ ℓ₂ : Fin k → Fin N) (hℓ₁ : ∀ i, ℓ₁ i ∈ L.I i)
                (hℓ₂ : ∀ i, ℓ₂ i ∈ L.I i)
                (f : ∀ i : Fin k, Fin (L.m i) → C)
                (hf : f ∈ Fintype.piFinset fun i => L.singleAcceptSet i (ℓ₁ i)),
                ℓ₁ = ℓ₂ → ((L.cEquiv ℓ₂ hℓ₂).symm (L.cEquiv ℓ₁ hℓ₁ ⟨f, hf⟩)).val = f := by
              rintro ℓ₁ _ hℓ₁ hℓ₂ f hf rfl; simp
            have hℓ_eq :
                (L.eEquiv.symm (L.eEquiv ⟨fun i => ((L.slotSearch i (w.slot i)).get (hall i)).2,
                  Fintype.mem_piFinset.mpr fun i =>
                    ((L.slotSearch_eq_some_iff i (w.slot i) _ _).mp (Option.some_get (hall i)).symm).1⟩)).val =
                fun i => ((L.slotSearch i (w.slot i)).get (hall i)).2 := by simp
            have hw_eq :
                ((L.cEquiv
                    (L.eEquiv.symm (L.eEquiv ⟨fun i => ((L.slotSearch i (w.slot i)).get (hall i)).2,
                      Fintype.mem_piFinset.mpr fun i =>
                        ((L.slotSearch_eq_some_iff i (w.slot i) _ _).mp (Option.some_get (hall i)).symm).1⟩)).val
                    (Fintype.mem_piFinset.mp (L.eEquiv.symm _).property)).symm
                  (L.cEquiv (fun i => ((L.slotSearch i (w.slot i)).get (hall i)).2)
                    (fun i => ((L.slotSearch_eq_some_iff i (w.slot i) _ _).mp (Option.some_get (hall i)).symm).1)
                    ⟨w.slot, Fintype.mem_piFinset.mpr fun i =>
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, _,
                        ((L.slotSearch_eq_some_iff i (w.slot i) _ _).mp (Option.some_get (hall i)).symm).2.1⟩⟩)).val =
                w.slot :=
              hc_eq _ _ _ _ _ _ hℓ_eq.symm
            have hmk : mkOut
                (L.eEquiv ⟨fun i => ((L.slotSearch i (w.slot i)).get (hall i)).2,
                  Fintype.mem_piFinset.mpr fun i =>
                    ((L.slotSearch_eq_some_iff i (w.slot i) _ _).mp (Option.some_get (hall i)).symm).1⟩,
                 L.cEquiv (fun i => ((L.slotSearch i (w.slot i)).get (hall i)).2)
                  (fun i => ((L.slotSearch_eq_some_iff i (w.slot i) _ _).mp (Option.some_get (hall i)).symm).1)
                  ⟨w.slot, Fintype.mem_piFinset.mpr fun i =>
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, _,
                      ((L.slotSearch_eq_some_iff i (w.slot i) _ _).mp (Option.some_get (hall i)).symm).2.1⟩⟩) =
                (((L.combineSel
                    (fun i => ((L.slotSearch i (w.slot i)).get (hall i)).2)
                    (fun i => ((L.slotSearch i (w.slot i)).get (hall i)).1),
                  fun j => honestVal H key.1
                    (L.combineSel
                      (fun i => ((L.slotSearch i (w.slot i)).get (hall i)).2)
                      (fun i => ((L.slotSearch i (w.slot i)).get (hall i)).1) j).1
                    (L.combineSel
                      (fun i => ((L.slotSearch i (w.slot i)).get (hall i)).2)
                      (fun i => ((L.slotSearch i (w.slot i)).get (hall i)).1) j).2),
                  fun i => ((L.slotSearch i (w.slot i)).get (hall i)).1), w) := by
              have hts_eq : ∀ i : Fin k,
                  firstFin (fun s => decide (w.slot i s ∈ L.A i ((L.slotSearch i (w.slot i)).get (hall i)).2)) =
                  some ((L.slotSearch i (w.slot i)).get (hall i)).1 := by
                intro i
                have hs := Option.some_get (hall i)
                obtain ⟨he, hct, hprev⟩ := (L.slotSearch_eq_some_iff i (w.slot i) _ _).mp hs.symm
                rw [firstFin_eq_some_iff]
                refine ⟨decide_eq_true hct, fun s hlt => decide_eq_false (hprev s hlt _ he)⟩
              have hts_get : (fun i : Fin k =>
                  (firstFin (fun s => decide (w.slot i s ∈ L.A i ((L.slotSearch i (w.slot i)).get (hall i)).2))).get
                    (Option.isSome_iff_ne_none.mpr (by rw [hts_eq i]; simp))) =
                  fun i => ((L.slotSearch i (w.slot i)).get (hall i)).1 := by
                funext i
                simp [hts_eq i]
              dsimp only [mkOut]
              simp only [hw_eq, hℓ_eq]
              cases w with | mk wslot =>
              exact congrArg (fun t =>
                (((L.combineSel (fun i => ((L.slotSearch i (wslot i)).get (hall i)).2) t,
                   fun j => honestVal H key.1
                     (L.combineSel (fun i => ((L.slotSearch i (wslot i)).get (hall i)).2) t j).1
                     (L.combineSel (fun i => ((L.slotSearch i (wslot i)).get (hall i)).2) t j).2),
                  t), LegacyChal.mk wslot)) hts_get
            rwa [hmk]
        · intro w₁ hw₁ w₂ hw₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
          obtain ⟨g₁, hg₁, -⟩ := hw₁
          obtain ⟨g₂, hg₂, -⟩ := hw₂
          have hall₁ : ∀ i, (L.slotSearch i (w₁.slot i)).isSome := by
            unfold legacySearch at hg₁; simp only [hk, ↓reduceDIte] at hg₁
            split_ifs at hg₁ with h; exact h
          have hall₂ : ∀ i, (L.slotSearch i (w₂.slot i)).isSome := by
            unfold legacySearch at hg₂; simp only [hk, ↓reduceDIte] at hg₂
            split_ifs at hg₂ with h; exact h
          dsimp only at heq
          rw [dite_eq_left_of_eq_true (eq_true hall₁), dite_eq_left_of_eq_true (eq_true hall₂)] at heq
          have h1 := (Prod.mk.inj heq).1
          have h2 := (Prod.mk.inj heq).2
          have hℓ : (fun i => ((L.slotSearch i (w₁.slot i)).get (hall₁ i)).2) =
              (fun i => ((L.slotSearch i (w₂.slot i)).get (hall₂ i)).2) :=
            congrArg Subtype.val (L.eEquiv.injective h1)
          have hcast : ∀ (ℓ₁ ℓ₂ : Fin k → Fin N) (hℓ₁ : ∀ i, ℓ₁ i ∈ L.I i) (hℓ₂ : ∀ i, ℓ₂ i ∈ L.I i)
              (f₁ f₂ : ∀ i : Fin k, Fin (L.m i) → C)
              (hf₁ : f₁ ∈ Fintype.piFinset fun i => L.singleAcceptSet i (ℓ₁ i))
              (hf₂ : f₂ ∈ Fintype.piFinset fun i => L.singleAcceptSet i (ℓ₂ i)),
              ℓ₁ = ℓ₂ →
              L.cEquiv ℓ₁ hℓ₁ ⟨f₁, hf₁⟩ = L.cEquiv ℓ₂ hℓ₂ ⟨f₂, hf₂⟩ →
              f₁ = f₂ := by
            rintro ℓ₁ _ hℓ₁ hℓ₂ f₁ f₂ hf₁ hf₂ rfl heqv
            exact congrArg Subtype.val ((L.cEquiv ℓ₁ hℓ₁).injective heqv)
          exact LegacyChal.ext (hcast _ _ _ _ _ _ _ _ hℓ h2)
      rw [hlhs, hsim]
      have hgt : L.gamma * L.theta =
          ((∏ i : Fin k, (L.I i).card *
              (Fintype.card C ^ L.m i - (Fintype.card C - L.a i) ^ L.m i) : ℕ) : ℝ≥0∞) /
          ((∏ i : Fin k, Fintype.card C ^ L.m i : ℕ) : ℝ≥0∞) := by
        unfold gamma theta gammaSlot thetaSlot
        rw [← Finset.prod_mul_distrib, Nat.cast_prod, Nat.cast_prod,
          ← ENNReal.prod_div_distrib (fun _ _ _ _ _ => Or.inr (ENNReal.natCast_ne_top _))]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hs0 : ((Fintype.card C ^ L.m i -
            (Fintype.card C - (L.I i).card * L.a i) ^ L.m i : ℕ) : ℝ≥0∞) ≠ 0 :=
          Nat.cast_ne_zero.mpr (L.card_slot_success_pos i).ne'
        have hstop : ((Fintype.card C ^ L.m i -
            (Fintype.card C - (L.I i).card * L.a i) ^ L.m i : ℕ) : ℝ≥0∞) ≠ ⊤ :=
          ENNReal.natCast_ne_top _
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
          ← mul_assoc _ ((Fintype.card C ^ L.m i -
            (Fintype.card C - (L.I i).card * L.a i) ^ L.m i : ℕ) : ℝ≥0∞),
          ENNReal.inv_mul_cancel hs0 hstop, one_mul]
      rw [hgt]
      have hM0 : ((∏ i : Fin k, (L.I i).card *
          (Fintype.card C ^ L.m i - (Fintype.card C - L.a i) ^ L.m i) : ℕ) : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.prod_pos fun i _ =>
          Nat.mul_pos (L.I_nonempty i).card_pos (L.card_singleAccept_pos i)).ne'
      have hMtop : ((∏ i : Fin k, (L.I i).card *
          (Fintype.card C ^ L.m i - (Fintype.card C - L.a i) ^ L.m i) : ℕ) : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.natCast_ne_top _
      have hrhs_eq :
          (((∏ i : Fin k, (L.I i).card *
              (Fintype.card C ^ L.m i - (Fintype.card C - L.a i) ^ L.m i) : ℕ) : ℝ≥0∞) /
            ((∏ i : Fin k, Fintype.card C ^ L.m i : ℕ) : ℝ≥0∞)) *
          (((Finset.univ.filter fun p : Dom => mkOut p ∈ E).card : ℝ≥0∞) /
            ((∏ i : Fin k, (L.I i).card *
              (Fintype.card C ^ L.m i - (Fintype.card C - L.a i) ^ L.m i) : ℕ) : ℝ≥0∞)) =
          ((Finset.univ.filter fun p : Dom => mkOut p ∈ E).card : ℝ≥0∞) /
            ((∏ i : Fin k, Fintype.card C ^ L.m i : ℕ) : ℝ≥0∞) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        calc _ = (((∏ i : Fin k, (L.I i).card *
                (Fintype.card C ^ L.m i - (Fintype.card C - L.a i) ^ L.m i) : ℕ) : ℝ≥0∞) *
              ((∏ i : Fin k, (L.I i).card *
                (Fintype.card C ^ L.m i - (Fintype.card C - L.a i) ^ L.m i) : ℕ) : ℝ≥0∞)⁻¹) *
              ((Finset.univ.filter fun p : Dom => mkOut p ∈ E).card : ℝ≥0∞) *
              ((∏ i : Fin k, Fintype.card C ^ L.m i : ℕ) : ℝ≥0∞)⁻¹ := by ring
          _ = _ := by rw [ENNReal.mul_inv_cancel hM0 hMtop, one_mul]
      rw [hrhs_eq]
      exact ENNReal.div_le_div_right (Nat.cast_le.mpr hcard_le) _
    · have hzero : Pr{let w ← $ᵗ (Chal k L.m C)}[
          ∃ g, L.constructionInj.search H key w = some g ∧ (g, w) ∈ E] = 0 :=
        prEvent_eq_zero_of_forall_not _ _ fun w ⟨g, hg, _⟩ => by
          change L.legacySearch H key w = some g at hg
          simp [legacySearch, hk] at hg
      rw [hzero]
      exact zero_le

/-- **Section 6.2.2 fixed-selection proof inside `Script.Construction` (`μ = 1`):**
    for any released payload `g₀` and any valid variant `g` on an injective commitment key,
    both the scalar selection `ℓ` AND the auxiliary subset selection `ts` are uniquely fixed
    to those of `g₀`. -/
theorem variant_selections_fixed {H : In X V 2 → V} {key : (Fin N → X) × (Fin N → V)}
    (hk : key.2 = commit H key.1) (hpk : Function.Injective key.2)
    {w₀ : Chal k L.m C} {g₀ : Payload N k L.m X V}
    (hw₀ : L.legacySearch H key w₀ = some g₀)
    {w : Chal k L.m C} {g : Payload N k L.m X V}
    (hchk : L.checkInj key.2 w g = true)
    (hmall : g.1 ∈ L.baseScheme.mall H key.2 (L.constructionInj.full g₀)) :
    (∀ i : Fin k, (g.1.1 (Fin.castAdd k i)).1 = (g₀.1.1 (Fin.castAdd k i)).1) ∧
    g.2 = g₀.2 := by
  unfold legacySearch at hw₀
  simp only [hk, ↓reduceDIte] at hw₀
  split_ifs at hw₀ with hall
  · cases Option.some.inj hw₀
    let ts₀ : ∀ i : Fin k, Fin (L.m i) := fun i => ((L.slotSearch i (w₀.slot i)).get (hall i)).1
    let ℓ₀ : Fin k → Fin N := fun i => ((L.slotSearch i (w₀.slot i)).get (hall i)).2
    have hℓ₀_mem : ∀ i : Fin k, ℓ₀ i ∈ L.I i := fun i =>
      ((L.slotSearch_eq_some_iff i (w₀.slot i) _ _).mp (Option.some_get (hall i)).symm).1
    have hmall' : (g.1.1, g.1.2) ∈ L.baseScheme.mall H (commit H key.1)
        (fun j => some (L.combineSel ℓ₀ ts₀ j,
          honestVal H key.1 (L.combineSel ℓ₀ ts₀ j).1 (L.combineSel ℓ₀ ts₀ j).2)) := by
      unfold Construction.full at hmall
      simpa only [constructionInj, baseScheme, hk, Prod.mk.eta] using hmall
    have hder := hashChain_mall_entry_le (bucketSecrets L.bucket) (fun _ _ _ => true)
      L.adm (Nat.add_pos_left L.hk k) H key.1 (hk ▸ hpk) _ _ (fun _ => rfl) g.1.1 g.1.2 hmall'
    have hadm := of_decide_eq_true hder.1
    rcases hadm with ⟨hdep0, hdep1, hinj_sc, helig_sc, haux_mem⟩
    have hdisc_sc : ∀ i : Fin k, ∃ j : Fin k, (g.1.1 (Fin.castAdd k i)).1 = ℓ₀ j := by
      intro i
      obtain ⟨j, hj1, hj2⟩ := hder.2 (Fin.castAdd k i)
      rw [hdep0 i] at hj2
      cases j using Fin.addCases with
      | left j' =>
        simp only [combineSel, Fin.addCases_left] at hj1
        exact ⟨j', hj1⟩
      | right j' =>
        simp only [combineSel, Fin.addCases_right] at hj2
        exact absurd hj2 (Nat.not_succ_le_zero 0)
    have hsc_fixed : ∀ n : ℕ, ∀ i : Fin k, i.val = n →
        (g.1.1 (Fin.castAdd k i)).1 = ℓ₀ i := by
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
        · have hprev : (g.1.1 (Fin.castAdd k j)).1 = ℓ₀ j :=
            ih j.val (by rw [← hin]; exact hlt) j rfl
          have heq : (g.1.1 (Fin.castAdd k i)).1 = (g.1.1 (Fin.castAdd k j)).1 := by
            rw [hj, hprev]
          exact absurd (hinj_sc heq) (ne_of_gt hlt)
    have hchkRaw := (of_decide_eq_true (Bool.and_eq_true_iff.mp hchk).2)
    have hts_fixed : g.2 = ts₀ := by
      funext i
      have haux_i : (g.1.1 (Fin.natAdd k i)).1 = L.auxIdx i (g.2 i) := (hchkRaw i).1
      obtain ⟨j, hj1, -⟩ := hder.2 (Fin.natAdd k i)
      cases j using Fin.addCases with
      | left j' =>
        simp only [combineSel, Fin.addCases_left] at hj1
        rw [haux_i] at hj1
        exact absurd hj1 (L.auxIdx_disj_scalar i (g.2 i) j' (ℓ₀ j') (hℓ₀_mem j'))
      | right j' =>
        simp only [combineSel, Fin.addCases_right] at hj1
        rw [haux_i] at hj1
        have hij : i = j' := by
          by_contra hne
          exact L.auxIdx_disj_slots i (g.2 i) j' (ts₀ j') hne hj1
        subst hij
        exact L.auxIdx_inj i hj1
    refine ⟨fun i => ?_, hts_fixed⟩
    simpa [combineSel] using hsc_fixed i.val i rfl

/-- **`μ = 1` ForgerBound for PQSB-Legacy:** `α = ∏ i, a_adv i / |C|`. -/
theorem forgerBound : L.constructionInj.ForgerBound L.alpha := by
  classical
  intro H key g₀ ⟨w₀, hw₀⟩
  by_cases hpk : Function.Injective key.2
  · have hk : key.2 = commit H key.1 := by
      change L.legacySearch H key w₀ = some g₀ at hw₀
      unfold legacySearch at hw₀
      split_ifs at hw₀ with h
      · exact h
    have hsub : Pr{let w ← $ᵗ (Chal k L.m C)}[
          ∃ g, L.constructionInj.check (L.constructionInj.base.pk key) w g = true ∧
            L.constructionInj.base.verify H (L.constructionInj.base.pk key)
              (L.constructionInj.baseOf g).1 (L.constructionInj.baseOf g).2 = true ∧
            L.constructionInj.baseOf g ∈
              L.constructionInj.base.mall H (L.constructionInj.base.pk key)
                (L.constructionInj.full g₀)] ≤
        Pr{let w ← $ᵗ (Chal k L.m C)}[
          ∀ i : Fin k, w.slot i (g₀.2 i) ∈ L.A_adv i (g₀.1.1 (Fin.castAdd k i)).1] := by
      refine prEvent_mono _ _ _ fun w ⟨g, hchk, _, hmall⟩ => ?_
      have hfix := L.variant_selections_fixed hk hpk hw₀ hchk hmall
      have hraw := of_decide_eq_true (Bool.and_eq_true_iff.mp hchk).2
      intro i
      have hi := (hraw i).2
      rw [hfix.1 i, hfix.2] at hi
      exact hi
    refine hsub.trans ?_
    rw [prEvent_uniformSample_eq_card_div, card_legacyChal]
    have hcard_eq : (Finset.univ.filter fun w : Chal k L.m C =>
          ∀ i : Fin k, w.slot i (g₀.2 i) ∈ L.A_adv i (g₀.1.1 (Fin.castAdd k i)).1).card =
        (Fintype.piFinset fun i : Fin k =>
          Fintype.piFinset fun s : Fin (L.m i) =>
            if s = g₀.2 i then L.A_adv i (g₀.1.1 (Fin.castAdd k i)).1 else Finset.univ).card := by
      refine Finset.card_nbij (fun w : Chal k L.m C => w.slot) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Fintype.mem_piFinset] at hw ⊢
        intro i s
        split_ifs with hs
        · subst hs; exact hw i
        · exact Finset.mem_univ _
      · intro w₁ _ w₂ _ h
        exact LegacyChal.ext h
      · intro f hf
        simp only [Finset.mem_coe, Fintype.mem_piFinset] at hf
        refine ⟨⟨f⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        simpa using hf i (g₀.2 i)
    rw [hcard_eq, Fintype.card_piFinset]
    have hslot : ∀ i : Fin k,
        (Fintype.piFinset fun s : Fin (L.m i) =>
          if s = g₀.2 i then L.A_adv i (g₀.1.1 (Fin.castAdd k i)).1 else Finset.univ).card ≤
        L.a_adv i * Fintype.card C ^ (L.m i - 1) := by
      intro i
      rw [Fintype.card_piFinset]
      have hsplit : (∏ s : Fin (L.m i),
            (if s = g₀.2 i then L.A_adv i (g₀.1.1 (Fin.castAdd k i)).1 else Finset.univ).card) =
          (L.A_adv i (g₀.1.1 (Fin.castAdd k i)).1).card *
            ∏ s ∈ Finset.univ.erase (g₀.2 i), (Finset.univ : Finset C).card := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (g₀.2 i))]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun s hs => ?_
        simp [Finset.ne_of_mem_erase hs]
      rw [hsplit, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (L.A_adv_card i _)
    have hcard_le :
        (∏ i : Fin k, (Fintype.piFinset fun s : Fin (L.m i) =>
          if s = g₀.2 i then L.A_adv i (g₀.1.1 (Fin.castAdd k i)).1 else Finset.univ).card) ≤
        ∏ i : Fin k, (L.a_adv i * Fintype.card C ^ (L.m i - 1)) :=
      Finset.prod_le_prod fun i _ => hslot i
    have hCpos : 0 < Fintype.card C := by
      obtain ⟨e, he⟩ := L.I_nonempty ⟨0, L.hk⟩
      have h0 : 0 < (L.A ⟨0, L.hk⟩ e).card := by rw [L.A_card _ e he]; exact L.a_pos _
      exact lt_of_lt_of_le h0 (Finset.card_le_univ _)
    have hC0 : (Fintype.card C : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hCpos.ne'
    have hCtop : (Fintype.card C : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc ((∏ i : Fin k, (Fintype.piFinset fun s : Fin (L.m i) =>
            if s = g₀.2 i then L.A_adv i (g₀.1.1 (Fin.castAdd k i)).1 else Finset.univ).card : ℕ) : ℝ≥0∞) /
          ((∏ i : Fin k, Fintype.card C ^ L.m i : ℕ) : ℝ≥0∞)
        ≤ ((∏ i : Fin k, (L.a_adv i * Fintype.card C ^ (L.m i - 1)) : ℕ) : ℝ≥0∞) /
          ((∏ i : Fin k, Fintype.card C ^ L.m i : ℕ) : ℝ≥0∞) :=
          ENNReal.div_le_div_right (Nat.cast_le.mpr hcard_le) _
      _ = L.alpha := by
          unfold alpha
          rw [Nat.cast_prod, Nat.cast_prod,
            ← ENNReal.prod_div_distrib (fun _ _ _ _ _ => Or.inr (ENNReal.natCast_ne_top _))]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hm1 : L.m i = (L.m i - 1) + 1 := (Nat.sub_add_cancel (L.m_pos i)).symm
          conv_lhs => rw [hm1]
          push_cast
          rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (pow_ne_zero _ hC0))
            (Or.inl (ENNReal.pow_ne_top hCtop))]
          calc ((L.a_adv i : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞) ^ (L.m i - 1)) *
                (((Fintype.card C : ℝ≥0∞) ^ (L.m i - 1))⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹)
              = (L.a_adv i : ℝ≥0∞) *
                ((Fintype.card C : ℝ≥0∞) ^ (L.m i - 1) * ((Fintype.card C : ℝ≥0∞) ^ (L.m i - 1))⁻¹) *
                (Fintype.card C : ℝ≥0∞)⁻¹ := by ring
            _ = (L.a_adv i : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
                rw [ENNReal.mul_inv_cancel (pow_ne_zero _ hC0) (ENNReal.pow_ne_top hCtop), mul_one]
  · have hzero : Pr{let w ← $ᵗ (Chal k L.m C)}[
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
    `Malleable.HashChain` (Proposition 1, `d = 2`, `E = 3N` links) +
    `bucketSecrets` (`ε = |B|⁻¹`, strict injectivity) + `SimSubset` (`Γ = ∏ i, Γ_i`, `Qs = 0`) +
    `μ = 1` fixed-selection `ForgerBound` (`α = ∏ i, a_adv i / |C|`) + keygen collision lift. -/
theorem pqsb_legacy_end_to_end_finite {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] [Nonempty R]
    (T Qc Qh : ℕ) (hT : 0 < T)
    (adv : Introspection.Script.Adversary (In X V 2) V (Fin N → V) M R (Chal k L.m C)
      (Payload N k L.m X V))
    (hQc : ∀ p, ∀ a ∈ support (adv p), a.Within Qc)
    (hQh : ∀ p, ∀ a ∈ support (adv p), a.HashWithin Qh) :
    let E := N * 3
    let baseBound :=
      (Qh + 1 : ℝ≥0∞) * (E : ℝ≥0∞) * (2 * (Fintype.card V : ℝ≥0∞)⁻¹ + (Fintype.card B : ℝ≥0∞)⁻¹) +
        ((E.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹
    L.constructionRaw.advantage T adv ≤
      (L.gamma + (1 - L.theta) ^ T) * baseBound +
      (Qc * L.theta⁻¹ + L.theta⁻¹ * L.theta⁻¹ : ℝ≥0∞) / Fintype.card R +
      (Qc + 1 : ℝ≥0∞) * L.alpha +
      (3 : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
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
      L.adm (Nat.add_pos_left L.hk k) (Fintype.card B : ℝ≥0∞)⁻¹ hguess hinj _ Qh hB1_within
  have hB2 : Malleable.advantage L.baseScheme (L.constructionInj.botReduction adv) ≤ baseBound :=
    HashChain.advantage_le_of_injective (bucketSecrets L.bucket) (fun _ _ _ => true)
      L.adm (Nat.add_pos_left L.hk k) (Fintype.card B : ℝ≥0∞)⁻¹ hguess hinj _ Qh hB2_within
  have hmain := L.constructionInj.unforgeable_uniform L.simulator L.alpha L.gamma L.theta
    L.forgerBound L.simulatable L.round_success_ge T Qc hT adv hQc
  have hlift := advantage_raw_le_inj_add_collision (bucketSecrets L.bucket) hinj
    (fun _ _ _ => true) L.adm (Nat.add_pos_left L.hk k)
    L.constructionRaw L.constructionInj rfl rfl rfl rfl
    (fun p w g hp => by simp [constructionRaw, constructionInj, checkInj, hp]) T adv
  calc L.constructionRaw.advantage T adv
      ≤ L.constructionInj.advantage T adv +
          ((2 + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := hlift
    _ ≤ (L.gamma * Malleable.advantage L.baseScheme (L.constructionInj.simReduction L.simulator adv) +
          (1 - L.theta) ^ T * Malleable.advantage L.baseScheme (L.constructionInj.botReduction adv) +
          (Qc * L.theta⁻¹ + L.theta⁻¹ * L.theta⁻¹ : ℝ≥0∞) / Fintype.card R +
          (Qc + 1 : ℝ≥0∞) * L.alpha) +
          (3 : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
        exact add_le_add hmain (by norm_num)
    _ ≤ (L.gamma * baseBound + (1 - L.theta) ^ T * baseBound +
          (Qc * L.theta⁻¹ + L.theta⁻¹ * L.theta⁻¹ : ℝ≥0∞) / Fintype.card R +
          (Qc + 1 : ℝ≥0∞) * L.alpha) +
          (3 : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
        gcongr
    _ = _ := by ring

/-- **End-to-End PQSB-Legacy One-Time Unforgeability (Unbounded `T → ∞`, No `B₂` Term):**
    Since `0 < L.theta`, the `T → ∞` limit eliminates the `B₂` timeout term completely. -/
theorem pqsb_legacy_end_to_end_unbounded {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] [Nonempty R]
    (Qc Qh : ℕ)
    (adv : Introspection.Script.Adversary (In X V 2) V (Fin N → V) M R (Chal k L.m C)
      (Payload N k L.m X V))
    (hQc : ∀ p, ∀ a ∈ support (adv p), a.Within Qc)
    (hQh : ∀ p, ∀ a ∈ support (adv p), a.HashWithin Qh) :
    let E := N * 3
    let baseBound :=
      (Qh + 1 : ℝ≥0∞) * (E : ℝ≥0∞) * (2 * (Fintype.card V : ℝ≥0∞)⁻¹ + (Fintype.card B : ℝ≥0∞)⁻¹) +
        ((E.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹
    L.constructionRaw.unboundedAdvantage adv ≤
      L.gamma * baseBound +
      (Qc * L.theta⁻¹ + L.theta⁻¹ * L.theta⁻¹ : ℝ≥0∞) / Fintype.card R +
      (Qc + 1 : ℝ≥0∞) * L.alpha +
      (3 : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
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
      L.adm (Nat.add_pos_left L.hk k) (Fintype.card B : ℝ≥0∞)⁻¹ hguess hinj _ Qh hB1_within
  have hmain := L.constructionInj.unforgeable_unbounded L.simulator L.alpha L.gamma L.theta
    L.forgerBound L.simulatable L.theta_pos L.round_success_ge Qc adv hQc
  have hlift := unboundedAdvantage_raw_le_inj_add_collision (bucketSecrets L.bucket) hinj
    (fun _ _ _ => true) L.adm (Nat.add_pos_left L.hk k)
    L.constructionRaw L.constructionInj rfl rfl rfl rfl
    (fun p w g hp => by simp [constructionRaw, constructionInj, checkInj, hp]) adv
  calc L.constructionRaw.unboundedAdvantage adv
      ≤ L.constructionInj.unboundedAdvantage adv +
          ((2 + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := hlift
    _ ≤ (L.gamma * Malleable.advantage L.baseScheme (L.constructionInj.simReduction L.simulator adv) +
          (Qc * L.theta⁻¹ + L.theta⁻¹ * L.theta⁻¹ : ℝ≥0∞) / Fintype.card R +
          (Qc + 1 : ℝ≥0∞) * L.alpha) +
          (3 : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
        exact add_le_add hmain (by norm_num)
    _ ≤ (L.gamma * baseBound +
          (Qc * L.theta⁻¹ + L.theta⁻¹ * L.theta⁻¹ : ℝ≥0∞) / Fintype.card R +
          (Qc + 1 : ℝ≥0∞) * L.alpha) +
          (3 : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
        gcongr

end LegacyParams
end Legacy

end Introspection.Script.PQSBInstantiation
