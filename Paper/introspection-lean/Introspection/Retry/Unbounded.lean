import Introspection.Retry.Uniform
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Unbounded `T → ∞` retry limit for Corollary 1 (`Introspection.Retry`).

    In `Introspection.Retry.Uniform`, `retry_bound_uniform` and `corollary_one_uniform` prove
    a cap-independent bound for every finite cap `T ≥ 1`. This module defines the genuine
    unbounded retry game semantics (where a signing request succeeds at some finite round
    `n : ℕ` — or no signing request is made — and divergence produces no forgery):

    - `Execution.winWithin`: the adversary wins with the signer succeeding within `T` rounds
      (or without making a signing request).
    - `Execution.winReqAt`: the adversary makes a signing request, the first `n` rounds fail,
      round `n` succeeds, and the adversary wins.
    - `winWithinProb` is monotone in `T` and telescopes exactly:
        `winWithinProb (T + 1) = winWithinProb T + winReqAtProb T`,
        `winWithinProb T = winWithinProb 0 + ∑ n ∈ Finset.range T, winReqAtProb n`.
    - `unboundedAdvantage := ⨆ T, winWithinProb T` equals the exact countable sum
      `winWithinProb 0 + ∑' n : ℕ, winReqAtProb n` over all finite termination rounds `n : ℕ`,
      and `winWithinProb T → unboundedAdvantage` as `T → ∞`.
    - `retry_bound_unbounded`, `corollary_one_unbounded`, and `limsup_retry_le` pass the
      cap-independent Corollary 1 bound to the `T → ∞` limit.
    - `ideal_all_fail_tendsto_zero` proves that for `0 < θ`, the probability that all `T`
      ideal rounds fail converges to `0` as `T → ∞`.

    This module proves classical probability limits in `ℝ≥0∞` over finite-domain random
    oracles; it makes no computational-hardness or quantum-security claim. -/
namespace Introspection.Retry
open OracleComp OracleSpec RowClient Collision Independent Products BaseGame
open scoped ENNReal Topology

section Helpers

private theorem fin_snoc_last {A : Type} {n : Nat} (xs : Fin n → A) (x : A) :
    (Fin.snoc xs x : Fin (n + 1) → A) (Fin.last n) = x :=
  Fin.snoc_last (α := fun _ => A) x xs

private theorem fin_snoc_castSucc {A : Type} {n : Nat} (xs : Fin n → A) (x : A) (i : Fin n) :
    (Fin.snoc xs x : Fin (n + 1) → A) i.castSucc = xs i :=
  Fin.snoc_castSucc (α := fun _ => A) x xs i

private theorem fin_cons_snoc {A : Type} {n : Nat} (a : A) (xs : Fin n → A) (b : A) :
    (Fin.cons a (Fin.snoc xs b) : Fin (n + 2) → A) =
      Fin.snoc (Fin.cons a xs : Fin (n + 1) → A) b := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change a = (Fin.snoc (Fin.cons a xs : Fin (n + 1) → A) b : Fin (n + 2) → A) (0 : Fin (n + 1)).castSucc
    rw [fin_snoc_castSucc, Fin.cons_zero]
  | succ j =>
    rw [Fin.cons_succ]
    cases j using Fin.lastCases with
    | last =>
      rw [fin_snoc_last]
      change b = (Fin.snoc (Fin.cons a xs : Fin (n + 1) → A) b : Fin (n + 2) → A) (Fin.last (n + 1))
      rw [fin_snoc_last]
    | cast k =>
      rw [fin_snoc_castSucc]
      change xs k = (Fin.snoc (Fin.cons a xs : Fin (n + 1) → A) b : Fin (n + 2) → A) k.succ.castSucc
      rw [fin_snoc_castSucc, Fin.cons_succ]

/-- `draws u (n + 1)` has the same distribution as drawing the prefix `Fin n → A` first
    and appending one independent draw `x ← u` at the final coordinate (`Fin.snoc`). -/
theorem draws_snoc {A : Type} (u : ProbComp A) (n : Nat) :
    draws u (n + 1) =ᵈ (do
      let xs ← draws u n
      let x ← u
      return Fin.snoc xs x) := by
  induction n with
  | zero =>
    simp only [draws, pure_bind]
    apply EvalDistEq.bind_right
    intro x
    have h : (Fin.cons x Fin.elim0 : Fin 1 → A) = Fin.snoc Fin.elim0 x := by
      funext i
      fin_cases i
      rfl
    rw [h]
  | succ n ih =>
    have h1 : draws u (n + 2) =ᵈ (do
        let a ← u
        let ys ← (do let xs ← draws u n; let x ← u; return Fin.snoc xs x)
        return Fin.cons a ys) :=
      EvalDistEq.bind_right u fun _ => ih.bind_left _
    have h2 : (do
        let a ← u
        let ys ← (do let xs ← draws u n; let x ← u; return Fin.snoc (α := fun _ => A) xs x)
        return Fin.cons (α := fun _ => A) a ys) =ᵈ (do
        let a ← u
        let xs ← draws u n
        let x ← u
        return Fin.snoc (α := fun _ => A) (Fin.cons (α := fun _ => A) a xs) x) := by
      simp only [bind_assoc, pure_bind]
      apply EvalDistEq.bind_right; intro a
      apply EvalDistEq.bind_right; intro xs
      apply EvalDistEq.bind_right; intro x
      rw [fin_cons_snoc]
    have h3 : (do
        let a ← u
        let xs ← draws u n
        let x ← u
        return Fin.snoc (α := fun _ => A) (Fin.cons (α := fun _ => A) a xs) x) =ᵈ (do
        let xs ← draws u (n + 1)
        let x ← u
        return Fin.snoc (α := fun _ => A) xs x) := by
      simp only [draws, bind_assoc, pure_bind]
      exact EvalDistEq.refl _
    exact (h1.trans h2).trans h3

/-- Prefix stability of `retrySign`: once a reply `some _` is produced within the first `T`
    rounds, appending one extra round at index `T` does not change the result or cache. -/
theorem retrySign_snoc_of_isSome {R N S : Type} [DecidableEq R] [DecidableEq S] :
    ∀ {T : Nat} (rounds : Fin T → R × List (List (Attempt N S)))
      (extra : R × List (List (Attempt N S))) (c : R → Cache S),
      (retrySign T rounds c).1.isSome = true →
      retrySign (T + 1) (Fin.snoc rounds extra) c = retrySign T rounds c
  | 0, _, _, _, h => by simp [retrySign] at h
  | T + 1, rounds, extra, c, h => by
    have h0 : (Fin.snoc rounds extra : Fin (T + 2) → R × List (List (Attempt N S))) 0 = rounds 0 :=
      fin_snoc_castSucc rounds extra 0
    have htail : (fun j : Fin (T + 1) =>
          (Fin.snoc rounds extra : Fin (T + 2) → R × List (List (Attempt N S))) j.succ) =
        Fin.snoc (fun j : Fin T => rounds j.succ) extra := by
      funext j
      cases j using Fin.lastCases with
      | last =>
        change (Fin.snoc rounds extra : Fin (T + 2) → R × List (List (Attempt N S))) (Fin.last (T + 1)) =
          (Fin.snoc (fun j : Fin T => rounds j.succ) extra : Fin (T + 1) → R × List (List (Attempt N S))) (Fin.last T)
        rw [fin_snoc_last, fin_snoc_last]
      | cast k =>
        change (Fin.snoc rounds extra : Fin (T + 2) → R × List (List (Attempt N S))) k.succ.castSucc =
          (Fin.snoc (fun j : Fin T => rounds j.succ) extra : Fin (T + 1) → R × List (List (Attempt N S))) k.castSucc
        rw [fin_snoc_castSucc, fin_snoc_castSucc]
    rw [retrySign] at h
    conv_lhs => rw [retrySign]
    conv_rhs => rw [retrySign]
    rw [h0]
    cases hrun : ((sign (rounds 0).2).real (c (rounds 0).1)).1 with
    | some pairs =>
      rfl
    | none =>
      simp only [hrun] at h ⊢
      rw [htail]
      exact retrySign_snoc_of_isSome (fun j => rounds j.succ) extra _ h

/-- If the first `T` rounds all fail (`(retrySign T rounds c).1 = none`), then `retrySign (T + 1)`
    with an appended round `extra` runs `extra` on the cache left by the first `T` rounds. -/
theorem retrySign_snoc_of_none {R N S : Type} [DecidableEq R] [DecidableEq S] :
    ∀ {T : Nat} (rounds : Fin T → R × List (List (Attempt N S)))
      (extra : R × List (List (Attempt N S))) (c : R → Cache S),
      (retrySign T rounds c).1 = none →
      retrySign (T + 1) (Fin.snoc rounds extra) c =
        let cT := (retrySign T rounds c).2
        let run := (sign extra.2).real (cT extra.1)
        let c' := Function.update cT extra.1 run.2
        (run.1.map (fun ps => (extra.1, ps)), c')
  | 0, rounds, extra, c, _ => by
    have h0 : (Fin.snoc rounds extra : Fin 1 → R × List (List (Attempt N S))) 0 = extra :=
      fin_snoc_last rounds extra
    simp only [retrySign, h0]
    cases hrun : ((sign extra.2).real (c extra.1)).1 with
    | none => simp
    | some ps => simp
  | T + 1, rounds, extra, c, h => by
    have h0 : (Fin.snoc rounds extra : Fin (T + 2) → R × List (List (Attempt N S))) 0 = rounds 0 :=
      fin_snoc_castSucc rounds extra 0
    have htail : (fun j : Fin (T + 1) =>
          (Fin.snoc rounds extra : Fin (T + 2) → R × List (List (Attempt N S))) j.succ) =
        Fin.snoc (fun j : Fin T => rounds j.succ) extra := by
      funext j
      cases j using Fin.lastCases with
      | last =>
        change (Fin.snoc rounds extra : Fin (T + 2) → R × List (List (Attempt N S))) (Fin.last (T + 1)) =
          (Fin.snoc (fun j : Fin T => rounds j.succ) extra : Fin (T + 1) → R × List (List (Attempt N S))) (Fin.last T)
        rw [fin_snoc_last, fin_snoc_last]
      | cast k =>
        change (Fin.snoc rounds extra : Fin (T + 2) → R × List (List (Attempt N S))) k.succ.castSucc =
          (Fin.snoc (fun j : Fin T => rounds j.succ) extra : Fin (T + 1) → R × List (List (Attempt N S))) k.castSucc
        rw [fin_snoc_castSucc, fin_snoc_castSucc]
    rw [retrySign] at h
    conv_lhs => rw [retrySign]
    rw [h0]
    cases hrun : ((sign (rounds 0).2).real (c (rounds 0).1)).1 with
    | some ps => simp [hrun] at h
    | none =>
      simp only [hrun] at h ⊢
      have h2 : (retrySign (T + 1) rounds c).2 =
          (retrySign T (fun j => rounds j.succ)
            (Function.update c (rounds 0).1 ((sign (rounds 0).2).real (c (rounds 0).1)).2)).2 := by
        conv_lhs => rw [retrySign]
        simp only [hrun]
      rw [h2, htail]
      exact retrySign_snoc_of_none (fun j => rounds j.succ) extra _ h

/-- For `0 < θ`, `(1 - θ) ^ T → 0` as `T → ∞` in `ℝ≥0∞`. -/
theorem pow_one_sub_tendsto_zero (θ : ℝ≥0∞) (hθ : 0 < θ) :
    Filter.Tendsto (fun T : Nat => (1 - θ) ^ T) Filter.atTop (nhds 0) := by
  have hlt : 1 - θ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ne_of_gt hθ)
  exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt

/-- Finite additivity of `prEvent` for two mutually exclusive events. -/
theorem prEvent_or_disjoint {α : Type} (mx : ProbComp α) (P Q : α → Prop)
    (h : ∀ x, ¬ (P x ∧ Q x)) :
    Pr{let x ← mx}[P x ∨ Q x] = Pr{let x ← mx}[P x] + Pr{let x ← mx}[Q x] := by
  have heq := prEvent_exists_finset_eq_sum (Finset.univ : Finset Bool) mx
    (fun b x => if b then Q x else P x) (fun x a _ b _ ha hb => by
      cases a <;> cases b <;> simp at ha hb ⊢
      · exact (h x ⟨ha, hb⟩).elim
      · exact (h x ⟨hb, ha⟩).elim)
  have hlhs : Pr{let x ← mx}[P x ∨ Q x] =
      Pr{let x ← mx}[∃ b ∈ (Finset.univ : Finset Bool), if b then Q x else P x] :=
    prEvent_congr mx _ _ fun x => by simp [or_comm]
  rw [hlhs, heq]
  simp [add_comm]

end Helpers

section UnboundedDefs
variable {P M₀ R N S : Type} {k T : Nat}
variable [DecidableEq M₀] [DecidableEq R] [DecidableEq S]

/-- The adversary wins the retry game AND (if it made a signing request) the signer
    terminates with a valid reply within the `T` rounds. In an unbounded retry signer,
    non-termination never delivers a reply, so winning in the unbounded game means
    `winWithin` holds for some finite `T`. -/
def Execution.winWithin (w : Execution P M₀ R N S k T) (verify : P → N → S → Bool) : Prop :=
  let pre := observe w.adv w.background
  match pre.1 with
  | .finish c => wins verify (List.ofFn w.keys) none w.background c = true
  | .request m next =>
    let run := retrySign T w.rounds (fun ρ => preCache w.background (m, ρ) pre.2)
    run.1.isSome = true ∧
      let o := cachedAll w.background m run.2
      wins verify (List.ofFn w.keys) (some m) o (observe (next run.1) o).1 = true

/-- The adversary makes a signing request, the first `T` rounds all fail, round `T`
    succeeds (index `Fin.last T` in `Fin (T + 1)`), and the adversary wins. -/
def Execution.winReqAt (w : Execution P M₀ R N S k (T + 1)) (verify : P → N → S → Bool) : Prop :=
  let pre := observe w.adv w.background
  match pre.1 with
  | .finish _ => False
  | .request m next =>
    let preC := fun ρ => preCache w.background (m, ρ) pre.2
    let prevRun := retrySign T (fun j : Fin T => w.rounds j.castSucc) preC
    let run := retrySign (T + 1) w.rounds preC
    prevRun.1 = none ∧ run.1.isSome = true ∧
      let o := cachedAll w.background m run.2
      wins verify (List.ofFn w.keys) (some m) o (observe (next run.1) o).1 = true

theorem Execution.winWithin_imp_win (w : Execution P M₀ R N S k T) (verify : P → N → S → Bool)
    (h : w.winWithin verify) : w.win verify := by
  unfold winWithin at h
  unfold win game
  cases hpre : (observe w.adv w.background).1 with
  | finish c => simpa only [hpre] using h
  | request m next =>
    simp only [hpre] at h ⊢
    exact h.2

/-- Extending an execution from `T` rounds to `T + 1` rounds by appending one round `(att, ρ)`. -/
def Execution.snoc (w : Execution P M₀ R N S k T) (att : Fin k → List (Attempt N S)) (ρ : R) :
    Execution P M₀ R N S k (T + 1) :=
  ⟨w.keys, Fin.snoc w.attempts att, Fin.snoc w.nonces ρ, w.background, w.adv⟩

omit [DecidableEq M₀] [DecidableEq R] [DecidableEq S] in
private theorem Execution.snoc_rounds (w : Execution P M₀ R N S k T)
    (att : Fin k → List (Attempt N S)) (ρ : R) :
    (w.snoc att ρ).rounds = Fin.snoc w.rounds (ρ, List.ofFn att) := by
  funext j
  cases j using Fin.lastCases with
  | last =>
    simp [Execution.snoc, Execution.rounds]
  | cast i =>
    simp [Execution.snoc, Execution.rounds]

omit [DecidableEq M₀] [DecidableEq R] [DecidableEq S] in
private theorem Execution.snoc_rounds_castSucc (w : Execution P M₀ R N S k T)
    (att : Fin k → List (Attempt N S)) (ρ : R) :
    (fun j : Fin T => (w.snoc att ρ).rounds j.castSucc) = w.rounds := by
  funext j
  simp [Execution.snoc_rounds]

/-- Exact disjoint decomposition of `winWithin` at `T + 1` into `winWithin` at `T` or
    exact termination at round `T` (`winReqAt`). -/
theorem Execution.winWithin_snoc_iff (w : Execution P M₀ R N S k T)
    (att : Fin k → List (Attempt N S)) (ρ : R) (verify : P → N → S → Bool) :
    (w.snoc att ρ).winWithin verify ↔
      w.winWithin verify ∨ (w.snoc att ρ).winReqAt verify := by
  unfold winWithin winReqAt
  simp only [Execution.snoc]
  cases hpre : (observe w.adv w.background).1 with
  | finish c => simp
  | request m next =>
    dsimp only
    have hsr : (w.snoc att ρ).rounds = Fin.snoc w.rounds (ρ, List.ofFn att) :=
      w.snoc_rounds att ρ
    have hcs : (fun j : Fin T => (w.snoc att ρ).rounds j.castSucc) = w.rounds :=
      w.snoc_rounds_castSucc att ρ
    change (let run := retrySign (T + 1) (w.snoc att ρ).rounds (fun ρ' => preCache w.background (m, ρ') (observe w.adv w.background).2)
            run.1.isSome = true ∧
              let o := cachedAll w.background m run.2
              wins verify (List.ofFn w.keys) (some m) o (observe (next run.1) o).1 = true) ↔ _
    rw [hsr]
    change _ ↔ _ ∨ (let preC := fun ρ' => preCache w.background (m, ρ') (observe w.adv w.background).2
            let prevRun := retrySign T (fun j : Fin T => (w.snoc att ρ).rounds j.castSucc) preC
            let run := retrySign (T + 1) (w.snoc att ρ).rounds preC
            prevRun.1 = none ∧ run.1.isSome = true ∧
              let o := cachedAll w.background m run.2
              wins verify (List.ofFn w.keys) (some m) o (observe (next run.1) o).1 = true)
    rw [hcs, hsr]
    set preC := fun ρ' => preCache w.background (m, ρ') (observe w.adv w.background).2
    dsimp only
    cases hprev : (retrySign T w.rounds preC).1 with
    | none =>
      constructor
      · intro h; exact Or.inr ⟨rfl, h.1, h.2⟩
      · rintro (h | h)
        · exact absurd h.1 (by simp)
        · exact ⟨h.2.1, h.2.2⟩
    | some r =>
      have hsome : (retrySign T w.rounds preC).1.isSome = true := by simp [hprev]
      have heq : retrySign (T + 1) (Fin.snoc w.rounds (ρ, List.ofFn att)) preC =
          retrySign T w.rounds preC :=
        retrySign_snoc_of_isSome w.rounds (ρ, List.ofFn att) preC hsome
      simp only [heq, hprev]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | h)
        · exact h
        · exact absurd h.1 (by simp)

theorem Execution.winWithin_disjoint_winReqAt (w : Execution P M₀ R N S k T)
    (att : Fin k → List (Attempt N S)) (ρ : R) (verify : P → N → S → Bool) :
    ¬ (w.winWithin verify ∧ (w.snoc att ρ).winReqAt verify) := by
  rintro ⟨hw, ha⟩
  unfold winWithin at hw
  unfold winReqAt at ha
  simp only [Execution.snoc_rounds_castSucc] at ha
  cases hpre : (observe w.adv w.background).1 with
  | finish c =>
    simp only [Execution.snoc, hpre] at ha
  | request m next =>
    simp only [hpre] at hw
    simp only [Execution.snoc, hpre] at ha
    rw [ha.1] at hw
    simp at hw

end UnboundedDefs

section Main
variable {K P M₀ R N S : Type} {k B D : Nat} [NeZero D]
variable [Fintype M₀] [Fintype R] [Fintype S] [SampleableType N] [SampleableType R]
variable [DecidableEq M₀] [DecidableEq R] [DecidableEq S]

/-- Probability of winning with the signer terminating within `T` rounds (or no request). -/
noncomputable def winWithinProb (scheme : Scheme K P N S) (client : AdversaryGen P M₀ R N S k)
    (T B D : Nat) [NeZero D] : ℝ≥0∞ :=
  Pr{let w ← experiment scheme client T B D}[w.winWithin scheme.verify]

/-- Probability of requesting a signature, failing rounds `0, …, n - 1`, succeeding at round
    `n`, and winning. -/
noncomputable def winReqAtProb (scheme : Scheme K P N S) (client : AdversaryGen P M₀ R N S k)
    (n B D : Nat) [NeZero D] : ℝ≥0∞ :=
  Pr{let w ← experiment scheme client (n + 1) B D}[w.winReqAt scheme.verify]

/-- **Unbounded retry advantage** of `client` against Construction 1: the monotone supremum
    over all finite caps `T` of the probability of winning with a terminating signing reply
    (equivalently, the exact countable sum over all termination rounds `n : ℕ`). -/
noncomputable def unboundedAdvantage (scheme : Scheme K P N S) (client : AdversaryGen P M₀ R N S k)
    (B D : Nat) [NeZero D] : ℝ≥0∞ :=
  ⨆ T : Nat, winWithinProb scheme client T B D

omit [DecidableEq M₀] [DecidableEq R] [DecidableEq S] in
private theorem experiment_snoc (scheme : Scheme K P N S) (client : AdversaryGen P M₀ R N S k)
    (T B D : Nat) [NeZero D] :
    experiment scheme client (T + 1) B D =ᵈ (do
      let keys ← draws scheme.keygen k
      let tapes ← draws (tape scheme keys B D) T
      let extraTape ← tape scheme keys B D
      let adv ← client (fun i => scheme.pk (keys i))
      let table ← $ᵗ (M₀ × R → S → Fin D)
      let nonces ← draws ($ᵗ R) T
      let extraNonce ← $ᵗ R
      return (prepare scheme keys tapes adv table nonces).snoc (slots extraTape) extraNonce) := by
  unfold experiment
  apply EvalDistEq.bind_right; intro keys
  refine (draws_snoc (tape scheme keys B D) T).bind_left _ |>.trans ?_
  simp only [bind_assoc, pure_bind]
  apply EvalDistEq.bind_right; intro tapes
  apply EvalDistEq.bind_right; intro extraTape
  apply EvalDistEq.bind_right; intro adv
  apply EvalDistEq.bind_right; intro table
  refine (draws_snoc ($ᵗ R) T).bind_left _ |>.trans ?_
  simp only [bind_assoc, pure_bind]
  apply EvalDistEq.bind_right; intro nonces
  apply EvalDistEq.bind_right; intro extraNonce
  have hslots : (fun j : Fin (T + 1) =>
      slots ((Fin.snoc (α := fun _ => (Fin k → Fin B → Fin D) × (Fin k → Fin B → N × S))
        tapes extraTape) j)) =
      Fin.snoc (fun j : Fin T => slots (tapes j)) (slots extraTape) := by
    funext j
    cases j using Fin.lastCases with
    | last => simp [Fin.snoc_last]
    | cast i => simp [Fin.snoc_castSucc]
  simp only [prepare, Execution.snoc, hslots]
  rfl

/-- Exact one-step telescoping identity:
    `winWithinProb (T + 1) = winWithinProb T + winReqAtProb T`. -/
theorem winWithinProb_succ (scheme : Scheme K P N S) (client : AdversaryGen P M₀ R N S k)
    (T B D : Nat) [NeZero D] :
    winWithinProb scheme client (T + 1) B D =
      winWithinProb scheme client T B D + winReqAtProb scheme client T B D := by
  unfold winWithinProb winReqAtProb
  let mx : ProbComp (Execution P M₀ R N S k T × (Fin k → List (Attempt N S)) × R) := do
    let keys ← draws scheme.keygen k
    let tapes ← draws (tape scheme keys B D) T
    let extraTape ← tape scheme keys B D
    let adv ← client (fun i => scheme.pk (keys i))
    let table ← $ᵗ (M₀ × R → S → Fin D)
    let nonces ← draws ($ᵗ R) T
    let extraNonce ← $ᵗ R
    return (prepare scheme keys tapes adv table nonces, slots extraTape, extraNonce)
  have h1 : experiment scheme client (T + 1) B D =ᵈ
      (fun z => z.1.snoc z.2.1 z.2.2) <$> mx := by
    simpa only [mx, map_eq_pure_bind, bind_assoc, pure_bind] using
      experiment_snoc scheme client T B D
  have h2 : experiment scheme client T B D =ᵈ Prod.fst <$> mx := by
    simp only [experiment, mx, map_eq_pure_bind, bind_assoc, pure_bind]
    apply EvalDistEq.bind_right; intro keys
    apply EvalDistEq.bind_right; intro tapes
    have hdrop1 : (do
        let _ ← tape scheme keys B D
        let adv ← client (fun i => scheme.pk (keys i))
        let table ← $ᵗ (M₀ × R → S → Fin D)
        let nonces ← draws ($ᵗ R) T
        let _ ← $ᵗ R
        return prepare scheme keys tapes adv table nonces) =ᵈ
        (do
        let adv ← client (fun i => scheme.pk (keys i))
        let table ← $ᵗ (M₀ × R → S → Fin D)
        let nonces ← draws ($ᵗ R) T
        return prepare scheme keys tapes adv table nonces) := by
      refine (EvalDistEq.bind_const (tape scheme keys B D) _).trans ?_
      apply EvalDistEq.bind_right; intro adv
      apply EvalDistEq.bind_right; intro table
      apply EvalDistEq.bind_right; intro nonces
      exact EvalDistEq.bind_const ($ᵗ R) _
    exact hdrop1.symm
  rw [h1.prEvent_eq, h2.prEvent_eq, h1.prEvent_eq]
  simp only [prEvent_map]
  have hiff : ∀ z : Execution P M₀ R N S k T × (Fin k → List (Attempt N S)) × R,
      (z.1.snoc z.2.1 z.2.2).winWithin scheme.verify ↔
        z.1.winWithin scheme.verify ∨ (z.1.snoc z.2.1 z.2.2).winReqAt scheme.verify :=
    fun z => z.1.winWithin_snoc_iff z.2.1 z.2.2 scheme.verify
  have hdisj : ∀ z : Execution P M₀ R N S k T × (Fin k → List (Attempt N S)) × R,
      ¬ (z.1.winWithin scheme.verify ∧ (z.1.snoc z.2.1 z.2.2).winReqAt scheme.verify) :=
    fun z => z.1.winWithin_disjoint_winReqAt z.2.1 z.2.2 scheme.verify
  rw [prEvent_congr mx _ _ hiff]
  exact prEvent_or_disjoint mx _ _ hdisj

theorem winWithinProb_mono (scheme : Scheme K P N S) (client : AdversaryGen P M₀ R N S k)
    (B D : Nat) [NeZero D] :
    Monotone (fun T => winWithinProb scheme client T B D) :=
  monotone_nat_of_le_succ fun T => by
    rw [winWithinProb_succ]
    exact le_self_add

theorem winWithinProb_eq_sum (scheme : Scheme K P N S) (client : AdversaryGen P M₀ R N S k)
    (T B D : Nat) [NeZero D] :
    winWithinProb scheme client T B D =
      winWithinProb scheme client 0 B D +
        ∑ n ∈ Finset.range T, winReqAtProb scheme client n B D := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [winWithinProb_succ, ih, Finset.sum_range_succ, add_assoc]

/-- The unbounded retry advantage equals the exact countable sum over the no-request event
    and all finite signing termination rounds `n : ℕ`. -/
theorem unboundedAdvantage_eq_tsum (scheme : Scheme K P N S) (client : AdversaryGen P M₀ R N S k)
    (B D : Nat) [NeZero D] :
    unboundedAdvantage scheme client B D =
      winWithinProb scheme client 0 B D +
        ∑' n : Nat, winReqAtProb scheme client n B D := by
  unfold unboundedAdvantage
  have hfun : (fun T => winWithinProb scheme client T B D) =
      fun T => winWithinProb scheme client 0 B D +
        ∑ n ∈ Finset.range T, winReqAtProb scheme client n B D :=
    funext fun T => winWithinProb_eq_sum scheme client T B D
  rw [hfun, ← ENNReal.add_iSup, ENNReal.tsum_eq_iSup_nat]

/-- The finite-cap terminating advantages converge to `unboundedAdvantage` as `T → ∞`. -/
theorem tendsto_winWithinProb (scheme : Scheme K P N S) (client : AdversaryGen P M₀ R N S k)
    (B D : Nat) [NeZero D] :
    Filter.Tendsto (fun T => winWithinProb scheme client T B D) Filter.atTop
      (nhds (unboundedAdvantage scheme client B D)) :=
  tendsto_atTop_iSup (winWithinProb_mono scheme client B D)

theorem winWithinProb_le_experiment (scheme : Scheme K P N S) (client : AdversaryGen P M₀ R N S k)
    (T B D : Nat) [NeZero D] :
    winWithinProb scheme client T B D ≤
      Pr{let w ← experiment scheme client T B D}[w.win scheme.verify] :=
  prEvent_mono _ _ _ fun w h => w.winWithin_imp_win scheme.verify h

/-- **Corollary 1, unbounded `T → ∞` generic form:** the unbounded retry advantage satisfies
    `unboundedAdvantage ≤ θ⁻¹ · Adv(single round, A') + (q/θ + 1/θ²) / |R|`.
    (Note: in `ℝ≥0∞`, `0⁻¹ = ⊤`, so non-vacuous finite bounds require `0 < θ`, as in
    `ideal_all_fail_tendsto_zero` and `Script.Construction.unforgeable_unbounded`.) -/
theorem retry_bound_unbounded [Nonempty R] (scheme : Scheme K P N S)
    (client : AdversaryGen P M₀ R N S k) (q : Nat) (θ : ℝ≥0∞)
    (hθ : ∀ keys : Fin k → K, (∀ i, keys i ∈ support scheme.keygen) →
      θ ≤ roundSuccess scheme keys B D)
    (hq : ∀ pk a, a ∈ support (client pk) → ∀ reply, Within reply a q) :
    unboundedAdvantage scheme client B D ≤
      θ⁻¹ * Pr{let w ← Sampled.experiment scheme (reduction client) B D}[
          w.realWin scheme.verify] +
        (q * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R := by
  refine iSup_le fun T => ?_
  calc winWithinProb scheme client T B D
      ≤ winWithinProb scheme client (T + 1) B D :=
        winWithinProb_mono scheme client B D (Nat.le_succ T)
    _ ≤ Pr{let w ← experiment scheme client (T + 1) B D}[w.win scheme.verify] :=
        winWithinProb_le_experiment scheme client (T + 1) B D
    _ ≤ _ := retry_bound_uniform scheme client q θ (Nat.succ_pos T) hθ hq

/-- **Corollary 1, unbounded `T → ∞` combined form** with Theorem 5. -/
theorem corollary_one_unbounded [NeZero k] [Fintype K] [Fintype N] [Nonempty M₀] [Nonempty R]
    [Nonempty S] [DecidableEq N] (scheme : Scheme K P N S)
    (client : AdversaryGen P M₀ R N S k) (q ell : Nat) (θ : ℝ≥0∞) (hB : 0 < B)
    (hN : Fintype.card N = 2 ^ ell)
    (hθ : ∀ keys : Fin k → K, (∀ i, keys i ∈ support scheme.keygen) →
      θ ≤ roundSuccess scheme keys B D)
    (hq : ∀ pk a, a ∈ support (client pk) → ∀ reply, Within reply a q) :
    ∃ best : Attacker P N S,
      unboundedAdvantage scheme client B D ≤
        θ⁻¹ * ((q + 1 : ℝ≥0∞) / D ^ k + (k ^ 2 * D : Nat) * advantage scheme best +
          (k * D : Nat) / (2 : ℝ≥0∞) ^ ell) +
        (q * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R := by
  obtain ⟨best, hbest⟩ := theorem_five (B := B) (D := D) scheme (reduction client) q ell hB hN
    (reduction_within client q hq)
  exact ⟨best, (retry_bound_unbounded scheme client q θ hθ hq).trans
    (add_le_add (mul_le_mul_right hbest _) le_rfl)⟩

/-- `limsup` of finite-cap Corollary 1 advantages also obeys the cap-independent bound. -/
theorem limsup_retry_le [Nonempty R] (scheme : Scheme K P N S)
    (client : AdversaryGen P M₀ R N S k) (q : Nat) (θ : ℝ≥0∞)
    (hθ : ∀ keys : Fin k → K, (∀ i, keys i ∈ support scheme.keygen) →
      θ ≤ roundSuccess scheme keys B D)
    (hq : ∀ pk a, a ∈ support (client pk) → ∀ reply, Within reply a q) :
    Filter.limsup (fun T => Pr{let w ← experiment scheme client T B D}[w.win scheme.verify])
      Filter.atTop ≤
      θ⁻¹ * Pr{let w ← Sampled.experiment scheme (reduction client) B D}[
          w.realWin scheme.verify] +
        (q * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R := by
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  exact retry_bound_uniform scheme client q θ hT hθ hq

omit [Fintype S] in
/-- Under `0 < θ`, the probability that all `T` ideal rounds fail converges to `0` as `T → ∞`. -/
theorem ideal_all_fail_tendsto_zero (scheme : Scheme K P N S) (θ : ℝ≥0∞) (hθpos : 0 < θ)
    (hθ : ∀ keys : Fin k → K, (∀ i, keys i ∈ support scheme.keygen) →
      θ ≤ roundSuccess scheme keys B D) :
    Filter.Tendsto (fun T : Nat =>
      Pr{let keys ← draws scheme.keygen k;
         let tapes ← draws (tape scheme keys B D) T}[
        ∀ j : Fin T, roundOk (List.ofFn (slots (tapes j))) = false]) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (pow_one_sub_tendsto_zero θ hθpos) (fun _ => zero_le) (fun T => ?_)
  have hrew : Pr{let keys ← draws scheme.keygen k; let tapes ← draws (tape scheme keys B D) T}[
        ∀ j : Fin T, roundOk (List.ofFn (slots (tapes j))) = false] =
      Pr{let tapes ← (draws scheme.keygen k >>= fun keys => draws (tape scheme keys B D) T)}[
        ∀ j : Fin T, roundOk (List.ofFn (slots (tapes j))) = false] := by
    simp only [prEvent_norm]
  rw [hrew]
  apply prEvent_bind_le_of_forall_le_of_support (draws scheme.keygen k)
    (fun keys => draws (tape scheme keys B D) T)
    (fun tapes => ∀ j : Fin T, roundOk (List.ofFn (slots (tapes j))) = false)
  intro keys hkeys
  let mx := do
    let xs ← draws (tape scheme keys B D) T
    let x ← tape scheme keys B D
    return (xs, x)
  have h1 : draws (tape scheme keys B D) T =ᵈ Prod.fst <$> mx := by
    simp only [mx, map_eq_pure_bind, bind_assoc, pure_bind]
    have hdrop : (do
        let xs ← draws (tape scheme keys B D) T
        let _ ← tape scheme keys B D
        pure xs) =ᵈ draws (tape scheme keys B D) T := by
      have h := EvalDistEq.bind_right (draws (tape scheme keys B D) T) fun xs =>
        EvalDistEq.bind_const (tape scheme keys B D) (pure xs)
      simpa only [bind_pure] using h
    exact hdrop.symm
  have h2 : draws (tape scheme keys B D) (T + 1) =ᵈ
      (fun p => (Fin.snoc p.1 p.2 : Fin (T + 1) → _)) <$> mx := by
    simpa only [mx, map_eq_pure_bind, bind_assoc, pure_bind] using
      draws_snoc (tape scheme keys B D) T
  have heq :
      Pr{let tapes ← draws (tape scheme keys B D) T}[
        ∀ j : Fin T, roundOk (List.ofFn (slots (tapes j))) = false] =
      Pr{let tapes ← draws (tape scheme keys B D) (T + 1)}[
        (∀ i' : Fin (T + 1), i' < Fin.last T →
          roundOk (List.ofFn (slots (tapes i'))) = false) ∧ True] := by
    rw [h1.prEvent_eq, h2.prEvent_eq]
    simp only [prEvent_map]
    refine prEvent_congr mx _ _ fun p => ?_
    constructor
    · intro h
      refine ⟨fun i' hi' => ?_, trivial⟩
      cases i' using Fin.lastCases with
      | last => exact absurd hi' (lt_irrefl _)
      | cast j =>
        rw [fin_snoc_castSucc]
        exact h j
    · rintro ⟨h, _⟩ j
      have hj : j.castSucc < Fin.last T := Fin.castSucc_lt_last j
      have h' := h j.castSucc hj
      rwa [fin_snoc_castSucc] at h'
  rw [heq]
  have hpref := draws_prefix (tape scheme keys B D)
    (fun t => roundOk (List.ofFn (slots t)) = false) (fun _ => True)
    (1 - roundSuccess scheme keys B D) (fail_prob scheme keys).le (Fin.last T)
  calc
    _ ≤ (1 - roundSuccess scheme keys B D) ^ (Fin.last T : Nat) *
          Pr{let _ ← tape scheme keys B D}[True] := hpref
    _ ≤ (1 - roundSuccess scheme keys B D) ^ T * 1 :=
          mul_le_mul_right (prEvent_le_one _) _
    _ ≤ (1 - θ) ^ T := by
          rw [mul_one]
          exact pow_le_pow_left' (tsub_le_tsub_left
            (hθ keys (Sampled.draws_support _ keys hkeys)) 1) _

end Main
end Introspection.Retry
