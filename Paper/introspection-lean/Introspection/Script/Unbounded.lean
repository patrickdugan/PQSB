import Introspection.Script.RetryComposition
import Introspection.Retry.Unbounded

/-! Unbounded `T → ∞` retry limit for Theorem 2 (`Introspection.Script.Construction`).

    In `RetryComposition.lean`, `unforgeable_uniform` and `retry_compose_budgeted` prove
    for every finite cap `T ≥ 1`:
      `c.advantage T adv ≤ Γ * Adv(B₁) + (1 - θ)^T * Adv(B₂) + (Qc/θ + 1/θ²)/|R| + (Qc + 1)*α`.

    This module formalizes the genuine unbounded `T → ∞` retry signer semantics and proves
    that for strictly positive per-round success probability `0 < θ`, the timeout term
    `(1 - θ)^T * Adv(B₂)` vanishes completely in the limit:

    1. **Exact operational semantics of the unbounded retry signer:**
       - `winsWithin`: the adversary wins with the signer succeeding in some round `< T`
         (or without requesting a signature).
       - `winsReqAt`: the adversary makes a signing request, rounds `0, …, n - 1` fail,
         round `n` succeeds, and the adversary wins.
       - `advantageWithin (T + 1) adv = advantageWithin T adv + advantageReqAt T adv`
         (exact telescoping identity).
       - `unboundedAdvantage adv := ⨆ T, advantageWithin T adv` equals the exact countable
         sum `advantageWithin 0 adv + ∑' n : ℕ, advantageReqAt n adv` over all finite
         termination rounds `n : ℕ`, and `advantageWithin T adv → unboundedAdvantage adv`.
    2. **Elimination of `B₂` as `T → ∞` (for `0 < θ`):**
       - `unforgeable_unbounded`:
           `c.unboundedAdvantage adv ≤ Γ * Adv(B₁) + (Qc/θ + 1/θ²)/|R| + (Qc + 1)*α`
         (no `B₂` timeout term!).
       - `limsup_advantage_le`: even for the finite-cap games where the adversary may
         continue after `⊥`,
           `limsup_{T → ∞} c.advantage T adv ≤ Γ * Adv(B₁) + (Qc/θ + 1/θ²)/|R| + (Qc + 1)*α`.
       - `retry_compose_unbounded_budgeted`: query-budgeted unbounded Theorem 2 with no `B₂`.
       - `ideal_all_fail_tendsto_zero`: for `0 < θ`, the ideal signer terminates almost surely
         (`Pr[all T ideal rounds fail] → 0` as `T → ∞`).

    This module proves classical probability limits in `ℝ≥0∞`; it makes no computational-hardness
    or quantum-security claim. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal Topology

section FinSnoc

/-- A uniform tuple on `Fin (n + 1)` splits as a uniform prefix on `Fin n` and an
    independent uniform final entry (`Fin.snoc`). -/
theorem prEvent_uniformSample_finSnoc {α : Type} [SampleableType α] {n : Nat}
    (p : (Fin (n + 1) → α) → Prop) :
    Pr{let v ← $ᵗ (Fin (n + 1) → α)}[p v] =
      Pr{let w ← $ᵗ (Fin n → α); let x ← $ᵗ α}[p (Fin.snoc w x)] := by
  refine (SampleableType.prEvent_uniformSample_pair_of_bijective
    (g := fun (w : Fin n → α) (x : α) => (Fin.snoc w x : Fin (n + 1) → α)) ?_ p).symm
  refine ⟨fun a b hab => ?_, fun v => ⟨(Fin.init v, v (Fin.last n)), Fin.snoc_init_self v⟩⟩
  obtain ⟨w₁, x₁⟩ := a
  obtain ⟨w₂, x₂⟩ := b
  simp only [Function.uncurry_apply_pair] at hab
  have hw : w₁ = w₂ := by
    funext i
    have := congrFun hab i.castSucc
    simpa [Fin.snoc_castSucc] using this
  have hx : x₁ = x₂ := by
    have := congrFun hab (Fin.last n)
    simpa [Fin.snoc_last] using this
  rw [hw, hx]

end FinSnoc

namespace Construction
variable {X V K P N S M R W G : Type} {t T : Nat}
variable (c : Construction X V K P N S t W G)

/-- Prefix stability of `rounds`: once a prefix list succeeds, appending further rounds
    cannot change the outcome. -/
theorem rounds_append_of_isSome (H : X → V) (k : K) (l₁ l₂ : List (R × W))
    (h : (c.rounds H k l₁).isSome = true) :
    c.rounds H k (l₁ ++ l₂) = c.rounds H k l₁ := by
  induction l₁ with
  | nil => simp [rounds] at h
  | cons x xs ih =>
    obtain ⟨ρ, w⟩ := x
    simp only [List.cons_append, rounds] at h ⊢
    cases hs : c.search H k w with
    | some g => rfl
    | none =>
      simp only [hs] at h ⊢
      exact ih h

theorem rounds_append_of_none (H : X → V) (k : K) (l₁ l₂ : List (R × W))
    (h : c.rounds H k l₁ = none) :
    c.rounds H k (l₁ ++ l₂) = c.rounds H k l₂ := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨ρ, w⟩ := x
    simp only [List.cons_append, rounds] at h ⊢
    cases hs : c.search H k w with
    | some g => simp [hs] at h
    | none =>
      simp only [hs] at h ⊢
      exact ih h

theorem ofFn_snoc {α : Type} {n : Nat} (f : Fin n → α) (x : α) :
    List.ofFn (Fin.snoc f x : Fin (n + 1) → α) = List.ofFn f ++ [x] := by
  induction n with
  | zero =>
    have h0 : (Fin.snoc f x : Fin 1 → α) 0 = x := Fin.snoc_last (α := fun _ => α) x f
    simp [List.ofFn_succ, h0]
  | succ n ih =>
    conv_lhs => rw [List.ofFn_succ]
    conv_rhs => rw [List.ofFn_succ]
    rw [List.cons_append]
    have h0 : (Fin.snoc f x : Fin (n + 2) → α) 0 = f 0 :=
      Fin.snoc_castSucc (α := fun _ => α) x f 0
    have htail : (fun i : Fin (n + 1) => (Fin.snoc f x : Fin (n + 2) → α) i.succ) =
        (Fin.snoc (fun i : Fin n => f i.succ) x : Fin (n + 1) → α) := by
      funext i
      cases i using Fin.lastCases with
      | last =>
        exact (Fin.snoc_last (α := fun _ => α) x f).trans
          (Fin.snoc_last (α := fun _ => α) x (fun i : Fin n => f i.succ)).symm
      | cast j =>
        exact (Fin.snoc_castSucc (α := fun _ => α) x f j.succ).trans
          (Fin.snoc_castSucc (α := fun _ => α) x (fun i : Fin n => f i.succ) j).symm
    rw [h0, htail, ih]

theorem sign_snoc_of_isSome (H : X → V) (chal : M × R → W) (k : K) (m : M)
    (ρs : Fin T → R) (ρ : R) (h : (c.sign H chal k m ρs).isSome = true) :
    c.sign H chal k m (Fin.snoc ρs ρ) = c.sign H chal k m ρs := by
  unfold sign at h ⊢
  have hr : (c.rounds H k (List.ofFn fun j => (ρs j, chal (m, ρs j)))).isSome = true := by
    simpa [Option.isSome_map] using h
  have hfn : (fun j : Fin (T + 1) =>
        ((Fin.snoc (α := fun _ => R) ρs ρ) j, chal (m, (Fin.snoc (α := fun _ => R) ρs ρ) j))) =
      Fin.snoc (α := fun _ => R × W) (fun j : Fin T => (ρs j, chal (m, ρs j))) (ρ, chal (m, ρ)) := by
    funext j
    cases j using Fin.lastCases with
    | last => simp [Fin.snoc_last]
    | cast i => simp [Fin.snoc_castSucc]
  rw [hfn, ofFn_snoc, c.rounds_append_of_isSome H k _ _ hr]

theorem sign_snoc_of_none (H : X → V) (chal : M × R → W) (k : K) (m : M)
    (ρs : Fin T → R) (ρ : R) (h : c.sign H chal k m ρs = none) :
    c.sign H chal k m (Fin.snoc ρs ρ) =
      (c.search H k (chal (m, ρ))).map (fun g => (ρ, g)) := by
  unfold sign at h ⊢
  have hr : c.rounds H k (List.ofFn fun j => (ρs j, chal (m, ρs j))) = none := by
    simpa [Option.map_eq_none_iff] using h
  have hfn : (fun j : Fin (T + 1) =>
        ((Fin.snoc (α := fun _ => R) ρs ρ) j, chal (m, (Fin.snoc (α := fun _ => R) ρs ρ) j))) =
      Fin.snoc (α := fun _ => R × W) (fun j : Fin T => (ρs j, chal (m, ρs j))) (ρ, chal (m, ρ)) := by
    funext j
    cases j using Fin.lastCases with
    | last => simp [Fin.snoc_last]
    | cast i => simp [Fin.snoc_castSucc]
  rw [hfn, ofFn_snoc, c.rounds_append_of_none H k _ _ hr]
  cases hs : c.search H k (chal (m, ρ)) <;> simp [rounds, hs]

/-- The adversary wins AND (if it made a signing request) the signer succeeds within the
    `T` rounds. This is the exact finite-horizon projection of the unbounded retry signer. -/
def winsWithin (H : X → V) (chal : M × R → W) (k : K) (ρs : Fin T → R)
    (a : Tree X V M R W G) : Prop :=
  match a.run H chal with
  | .output m ρ g => c.verify H chal (c.base.pk k) m ρ g = true
  | .request m next =>
    let reply := c.sign H chal k m ρs
    reply.isSome = true ∧
      let out := (next reply).run H chal
      out.1 ≠ m ∧ c.verify H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true

/-- The adversary makes a signing request, the first `n` rounds fail, round `n` succeeds,
    and the adversary wins. -/
def winsReqAt (H : X → V) (chal : M × R → W) (k : K) (ρs : Fin (n + 1) → R)
    (a : Tree X V M R W G) : Prop :=
  match a.run H chal with
  | .output _ _ _ => False
  | .request m next =>
    c.sign H chal k m (Fin.init ρs) = none ∧
      let reply := c.sign H chal k m ρs
      reply.isSome = true ∧
        let out := (next reply).run H chal
        out.1 ≠ m ∧ c.verify H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true

theorem winsWithin_imp_wins (H : X → V) (chal : M × R → W) (k : K) (ρs : Fin T → R)
    (a : Tree X V M R W G) (h : c.winsWithin H chal k ρs a) :
    c.wins H chal k ρs a := by
  unfold winsWithin at h
  unfold wins
  cases hp : a.run H chal with
  | output m ρ g => simpa only [hp] using h
  | request m next =>
    simp only [hp] at h ⊢
    exact h.2

theorem winsWithin_snoc_iff (H : X → V) (chal : M × R → W) (k : K) (ρs : Fin T → R) (ρ : R)
    (a : Tree X V M R W G) :
    c.winsWithin H chal k (Fin.snoc ρs ρ) a ↔
      c.winsWithin H chal k ρs a ∨ c.winsReqAt H chal k (Fin.snoc ρs ρ) a := by
  unfold winsWithin winsReqAt
  rw [Fin.init_snoc]
  cases hp : a.run H chal with
  | output m ρ' g => simp
  | request m next =>
    dsimp only
    cases hs : c.sign H chal k m ρs with
    | none =>
      constructor
      · intro h; exact Or.inr ⟨rfl, h.1, h.2⟩
      · rintro (h | h)
        · exact absurd h.1 (by simp)
        · exact ⟨h.2.1, h.2.2⟩
    | some rg =>
      have hsome : (c.sign H chal k m ρs).isSome = true := by simp [hs]
      have heq := c.sign_snoc_of_isSome H chal k m ρs ρ hsome
      constructor
      · intro h
        left
        simpa only [heq, hs] using h
      · rintro (h | h)
        · simpa only [heq, hs] using h
        · exact absurd h.1 (by simp)

theorem winsWithin_disjoint_winsReqAt (H : X → V) (chal : M × R → W) (k : K) (ρs : Fin T → R)
    (ρ : R) (a : Tree X V M R W G) :
    ¬ (c.winsWithin H chal k ρs a ∧ c.winsReqAt H chal k (Fin.snoc ρs ρ) a) := by
  rintro ⟨hw, ha⟩
  unfold winsWithin at hw
  unfold winsReqAt at ha
  rw [Fin.init_snoc] at ha
  cases hp : a.run H chal with
  | output m ρ' g => simp only [hp] at ha
  | request m next =>
    simp only [hp] at hw ha
    rw [ha.1] at hw
    simp at hw

section Limits
variable [Fintype X] [DecidableEq X] [SampleableType V]
variable [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R]
variable [SampleableType W] [SampleableType R]

/-- Probability of winning with the signer terminating within `T` rounds (or no request). -/
noncomputable def advantageWithin (T : Nat) (adv : Adversary X V P M R W G) : ℝ≥0∞ :=
  Pr{let w ← c.experiment T adv}[c.winsWithin w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2]

/-- Probability of requesting a signature, failing rounds `0, …, n - 1`, succeeding at round
    `n`, and winning. -/
noncomputable def advantageReqAt (n : Nat) (adv : Adversary X V P M R W G) : ℝ≥0∞ :=
  Pr{let w ← c.experiment (n + 1) adv}[c.winsReqAt w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2]

/-- **Unbounded retry advantage** of `adv` against `Construction`: the monotone limit over
    finite caps `T` of winning with a terminating signing execution (equivalently, the exact
    countable sum over all finite termination rounds `n : ℕ`). -/
noncomputable def unboundedAdvantage (adv : Adversary X V P M R W G) : ℝ≥0∞ :=
  ⨆ T : Nat, c.advantageWithin T adv

theorem advantageWithin_succ (T : Nat) (adv : Adversary X V P M R W G) :
    c.advantageWithin (T + 1) adv =
      c.advantageWithin T adv + c.advantageReqAt T adv := by
  unfold advantageWithin advantageReqAt experiment
  simp only [prEvent_norm]
  have hstep : ∀ (H : X → V) (chal : M × R → W) (k : K) (a : Tree X V M R W G),
      Pr{let ρs ← $ᵗ (Fin (T + 1) → R)}[c.winsWithin H chal k ρs a] =
        Pr{let ρs ← $ᵗ (Fin T → R)}[c.winsWithin H chal k ρs a] +
        Pr{let ρs ← $ᵗ (Fin (T + 1) → R)}[c.winsReqAt H chal k ρs a] := by
    intro H chal k a
    rw [prEvent_uniformSample_finSnoc (fun ρs => c.winsWithin H chal k ρs a),
      prEvent_uniformSample_finSnoc (fun ρs => c.winsReqAt H chal k ρs a)]
    let mx : ProbComp ((Fin T → R) × R) := do
      let ρs ← $ᵗ (Fin T → R)
      let ρ ← $ᵗ R
      return (ρs, ρ)
    have h1 : Pr{let ρs ← $ᵗ (Fin T → R); let ρ ← $ᵗ R}[
        c.winsWithin H chal k (Fin.snoc ρs ρ) a] =
        Pr{let z ← mx}[c.winsWithin H chal k (Fin.snoc z.1 z.2) a] := by
      simp only [mx, prEvent_norm]
    have h2 : Pr{let ρs ← $ᵗ (Fin T → R)}[c.winsWithin H chal k ρs a] =
        Pr{let z ← mx}[c.winsWithin H chal k z.1 a] := by
      simp only [mx, prEvent_norm]
      exact (SampleableType.prEvent_uniformSample_fst (β := R)
        (fun ρs => c.winsWithin H chal k ρs a)).symm.trans
        (SampleableType.prEvent_uniformSample_prod
          (fun z : (Fin T → R) × R => c.winsWithin H chal k z.1 a))
    have h3 : Pr{let ρs ← $ᵗ (Fin T → R); let ρ ← $ᵗ R}[
        c.winsReqAt H chal k (Fin.snoc ρs ρ) a] =
        Pr{let z ← mx}[c.winsReqAt H chal k (Fin.snoc z.1 z.2) a] := by
      simp only [mx, prEvent_norm]
    rw [h1, h2, h3]
    rw [prEvent_congr mx _ _ fun z => c.winsWithin_snoc_iff H chal k z.1 z.2 a]
    exact Introspection.Retry.prEvent_or_disjoint mx _ _ fun z =>
      c.winsWithin_disjoint_winsReqAt H chal k z.1 z.2 a
  have lift : ∀ {α : Type} (mx : ProbComp α) (f g₁ g₂ : α → ProbComp Prop),
      (∀ a, prEvent (f a) = prEvent (g₁ a) + prEvent (g₂ a)) →
      prEvent (mx >>= f) = prEvent (mx >>= g₁) + prEvent (mx >>= g₂) := by
    intro α mx f g₁ g₂ h
    let : MeasurableSpace α := ⊤
    rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete, prEvent_bind_of_discrete]
    simp_rw [h]
    exact MeasureTheory.lintegral_add_right _ Measurable.of_discrete
  refine lift _ _ _ _ fun H => lift _ _ _ _ fun chal => lift _ _ _ _ fun k =>
    lift _ _ _ _ fun a => ?_
  simpa only [prEvent_norm] using hstep H chal k a

theorem advantageWithin_mono (adv : Adversary X V P M R W G) :
    Monotone (fun T => c.advantageWithin T adv) :=
  monotone_nat_of_le_succ fun T => by
    rw [c.advantageWithin_succ T adv]
    exact le_self_add

theorem advantageWithin_eq_sum (T : Nat) (adv : Adversary X V P M R W G) :
    c.advantageWithin T adv =
      c.advantageWithin 0 adv + ∑ n ∈ Finset.range T, c.advantageReqAt n adv := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [c.advantageWithin_succ T adv, ih, Finset.sum_range_succ, add_assoc]

/-- The unbounded advantage equals the exact countable sum over the no-request event and
    all finite signing termination rounds `n : ℕ`. -/
theorem unboundedAdvantage_eq_tsum (adv : Adversary X V P M R W G) :
    c.unboundedAdvantage adv =
      c.advantageWithin 0 adv + ∑' n : Nat, c.advantageReqAt n adv := by
  unfold unboundedAdvantage
  have hfun : (fun T => c.advantageWithin T adv) =
      fun T => c.advantageWithin 0 adv + ∑ n ∈ Finset.range T, c.advantageReqAt n adv :=
    funext fun T => c.advantageWithin_eq_sum T adv
  rw [hfun, ← ENNReal.add_iSup, ENNReal.tsum_eq_iSup_nat]

/-- The finite-cap terminating advantages converge to `unboundedAdvantage` as `T → ∞`. -/
theorem tendsto_advantageWithin (adv : Adversary X V P M R W G) :
    Filter.Tendsto (fun T => c.advantageWithin T adv) Filter.atTop
      (nhds (c.unboundedAdvantage adv)) :=
  tendsto_atTop_iSup (c.advantageWithin_mono adv)

theorem advantageWithin_le_advantage (T : Nat) (adv : Adversary X V P M R W G) :
    c.advantageWithin T adv ≤ c.advantage T adv :=
  prEvent_mono _ _ _ fun w h => c.winsWithin_imp_wins w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 h

/-- Helper: if `x ≤ B + (1 - θ)^T * C` for all `T ≥ 1`, with `0 < θ` and `C ≤ 1`, then
    `x ≤ B`. Used to eliminate the `B₂` timeout term in the `T → ∞` limit. -/
theorem le_of_forall_add_pow_mul_le {x B C θ : ℝ≥0∞} (hθ : 0 < θ) (hC : C ≤ 1)
    (h : ∀ T : Nat, 0 < T → x ≤ B + (1 - θ) ^ T * C) : x ≤ B := by
  have ht0 : Filter.Tendsto (fun T : Nat => (1 - θ) ^ T * C) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (Introspection.Retry.pow_one_sub_tendsto_zero θ hθ) (fun _ => zero_le) (fun T => ?_)
    exact mul_le_of_le_one_right' hC
  have ht : Filter.Tendsto (fun T : Nat => B + (1 - θ) ^ T * C) Filter.atTop (nhds B) := by
    simpa only [add_zero] using tendsto_const_nhds.add ht0
  exact ge_of_tendsto ht (by filter_upwards [Filter.eventually_ge_atTop 1] with T hT; exact h T hT)

/-- **Theorem 2 (`thm:script`), unbounded `T → ∞` limit:** under a strictly positive fresh-round
    success lower bound `0 < θ`, the timeout term `(1 - θ)^T * Adv_base(B₂)` vanishes in the
    limit, yielding the exact paper bound with ONLY `B₁`:
      `c.unboundedAdvantage adv ≤ Γ * Adv_base(B₁) + (Qc/θ + 1/θ²)/|R| + (Qc + 1) * α`. -/
theorem unforgeable_unbounded (sim : Simulator X V P N S t G W) (α Γ θ : ℝ≥0∞)
    (hα : c.ForgerBound α) (hΓ : c.Simulatable sim Γ)
    (hθpos : 0 < θ)
    (hθ : ∀ H, ∀ k ∈ support (c.base.keygen H),
      θ ≤ Pr{let w ← $ᵗ W}[(c.search H k w).isSome])
    (Qc : Nat) (adv : Adversary X V P M R W G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc) :
    c.unboundedAdvantage adv ≤
      Γ * Malleable.advantage c.base (c.simReduction sim adv) +
      (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α := by
  refine iSup_le fun T₀ => ?_
  refine le_of_forall_add_pow_mul_le (C := Malleable.advantage c.base (c.botReduction adv))
    hθpos (prEvent_le_one _) fun T hT => ?_
  have hle : T₀ ≤ max T₀ T := le_max_left _ _
  have hpos : 0 < max T₀ T := lt_of_lt_of_le hT (le_max_right _ _)
  have hpow : (1 - θ) ^ max T₀ T ≤ (1 - θ) ^ T :=
    pow_le_pow_of_le_one zero_le tsub_le_self (le_max_right _ _)
  calc c.advantageWithin T₀ adv
      ≤ c.advantageWithin (max T₀ T) adv := c.advantageWithin_mono adv hle
    _ ≤ c.advantage (max T₀ T) adv := c.advantageWithin_le_advantage (max T₀ T) adv
    _ ≤ Γ * Malleable.advantage c.base (c.simReduction sim adv) +
        (1 - θ) ^ max T₀ T * Malleable.advantage c.base (c.botReduction adv) +
        (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α :=
        c.unforgeable_uniform sim α Γ θ hα hΓ hθ (max T₀ T) Qc hpos adv hadv
    _ ≤ Γ * Malleable.advantage c.base (c.simReduction sim adv) +
        (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α +
        (1 - θ) ^ T * Malleable.advantage c.base (c.botReduction adv) := by
        have : (1 - θ) ^ max T₀ T * Malleable.advantage c.base (c.botReduction adv) ≤
            (1 - θ) ^ T * Malleable.advantage c.base (c.botReduction adv) := by gcongr
        calc _ = (Γ * Malleable.advantage c.base (c.simReduction sim adv) +
                  (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) +
                 (1 - θ) ^ max T₀ T * Malleable.advantage c.base (c.botReduction adv) := by ring
          _ ≤ _ := add_le_add le_rfl this

/-- **Theorem 2 (`thm:script`), `limsup` of finite-cap advantages:** even when the adversary
    is allowed to continue after `⊥`, taking `limsup_{T → ∞}` under `0 < θ` eliminates `B₂`. -/
theorem limsup_advantage_le (sim : Simulator X V P N S t G W) (α Γ θ : ℝ≥0∞)
    (hα : c.ForgerBound α) (hΓ : c.Simulatable sim Γ)
    (hθpos : 0 < θ)
    (hθ : ∀ H, ∀ k ∈ support (c.base.keygen H),
      θ ≤ Pr{let w ← $ᵗ W}[(c.search H k w).isSome])
    (Qc : Nat) (adv : Adversary X V P M R W G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc) :
    Filter.limsup (fun T => c.advantage T adv) Filter.atTop ≤
      Γ * Malleable.advantage c.base (c.simReduction sim adv) +
      (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α := by
  set B := Γ * Malleable.advantage c.base (c.simReduction sim adv) +
    (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α
  set C := Malleable.advantage c.base (c.botReduction adv)
  have ht0 : Filter.Tendsto (fun T : Nat => (1 - θ) ^ T * C) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (Introspection.Retry.pow_one_sub_tendsto_zero θ hθpos) (fun _ => zero_le)
      (fun _ => mul_le_of_le_one_right' (prEvent_le_one _))
  have ht : Filter.Tendsto (fun T : Nat => B + (1 - θ) ^ T * C) Filter.atTop (nhds B) := by
    simpa only [add_zero] using tendsto_const_nhds.add ht0
  have hle : Filter.limsup (fun T => c.advantage T adv) Filter.atTop ≤
      Filter.limsup (fun T => B + (1 - θ) ^ T * C) Filter.atTop := by
    refine Filter.limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [Filter.eventually_ge_atTop 1] with T hT
    have h := c.unforgeable_uniform sim α Γ θ hα hΓ hθ T Qc hT adv hadv
    calc c.advantage T adv
        ≤ _ := h
      _ = B + (1 - θ) ^ T * C := by simp only [B, C]; ring
  exact hle.trans (le_of_eq ht.limsup_eq)

/-- **Query-budgeted unbounded Theorem 2 (`T → ∞`, no `B₂` term):** combines
    `unforgeable_unbounded` with `simReduction_within` to yield a single closed-form bound
    using only an assumed base-signature bound `ε_sim` for `Qh + Qs` queries to `H`. -/
theorem retry_compose_unbounded_budgeted (sim : Simulator X V P N S t G W) (α Γ θ ε_sim : ℝ≥0∞)
    (hα : c.ForgerBound α) (hΓ : c.Simulatable sim Γ)
    (hθpos : 0 < θ)
    (hθ : ∀ H, ∀ k ∈ support (c.base.keygen H),
      θ ≤ Pr{let w ← $ᵗ W}[(c.search H k w).isSome])
    (Qc Qh Qs : Nat) (adv : Adversary X V P M R W G)
    (hQc : ∀ p, ∀ a ∈ support (adv p), a.Within Qc)
    (hQh : ∀ p, ∀ a ∈ support (adv p), a.HashWithin Qh)
    (hQs : ∀ p, ∀ s ∈ support (sim p), s.Within Qs)
    (hBaseSim : ∀ B : Malleable.Adversary X V P N S t,
      (∀ p, ∀ b ∈ support (B p), b.Within (Qh + Qs)) → Malleable.advantage c.base B ≤ ε_sim) :
    c.unboundedAdvantage adv ≤
      Γ * ε_sim + (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α := by
  have h1 := c.unforgeable_unbounded sim α Γ θ hα hΓ hθpos hθ Qc adv hQc
  have hB1 : Malleable.advantage c.base (c.simReduction sim adv) ≤ ε_sim :=
    hBaseSim _ (c.simReduction_within sim adv Qh Qs hQh hQs)
  exact h1.trans (by gcongr)

omit [DecidableEq X] in
/-- Under `0 < θ`, the ideal signer fails all `T` rounds with probability tending to `0` as
    `T → ∞` (almost-sure termination of the ideal unbounded retry signer). -/
theorem ideal_all_fail_tendsto_zero (θ : ℝ≥0∞) (hθpos : 0 < θ)
    (hθ : ∀ H, ∀ k ∈ support (c.base.keygen H),
      θ ≤ Pr{let w ← $ᵗ W}[(c.search H k w).isSome]) :
    Filter.Tendsto (fun T : Nat =>
      Pr{let H ← $ᵗ (X → V); let k ← c.base.keygen H; let ws ← $ᵗ (Fin T → W)}[
        ∀ j : Fin T, c.search H k (ws j) = none]) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Introspection.Retry.pow_one_sub_tendsto_zero θ hθpos) (fun _ => zero_le) (fun T => ?_)
  refine prEvent_bind_le' _ _ _ fun H _ => prEvent_bind_le' _ _ _ fun k hk => ?_
  have hfail : Pr{let w ← $ᵗ W}[c.search H k w = none] ≤ 1 - θ := by
    have hnot : Pr{let w ← $ᵗ W}[¬ (c.search H k w).isSome] ≤ 1 - θ := by
      rw [prEvent_not_eq_one_sub]
      exact tsub_le_tsub_left (hθ H k hk) 1
    exact (prEvent_mono _ _ _ fun w hw => by simp [hw]).trans hnot
  clear hθ hk hθpos
  induction T with
  | zero =>
    rw [pow_zero]
    exact prEvent_le_one _
  | succ T ih =>
    rw [prEvent_uniformSample_finCons]
    calc Pr{let x ← $ᵗ W; let ws ← $ᵗ (Fin T → W)}[
            ∀ j : Fin (T + 1), c.search H k (Fin.cons (α := fun _ => W) x ws j) = none]
        ≤ Pr{let x ← $ᵗ W; let ws ← $ᵗ (Fin T → W)}[
            c.search H k x = none ∧ ∀ j : Fin T, c.search H k (ws j) = none] := by
          refine prEvent_bind_mono' _ _ _ fun x _ => prEvent_mono _ _ _ fun ws h => ?_
          exact ⟨by simpa using h 0, fun j => by simpa using h j.succ⟩
      _ = Pr{let x ← $ᵗ W}[c.search H k x = none] *
            Pr{let ws ← $ᵗ (Fin T → W)}[∀ j : Fin T, c.search H k (ws j) = none] :=
          prEvent_bind_bind_and _ _ _ _
      _ ≤ (1 - θ) * (1 - θ) ^ T := mul_le_mul' hfail ih
      _ = (1 - θ) ^ (T + 1) := by rw [pow_succ']

end Limits
end Construction
end Introspection.Script
