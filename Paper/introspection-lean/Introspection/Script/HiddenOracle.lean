import Introspection.Script.Unbounded

/-! Theorem 2 (`thm:script`) with nonzero hidden-oracle-input error `ε_hid` inside a concrete
    `Script.Construction` (Paper Definition 5, Theorem 2, and Appendix F).

    In `Script/Basic.lean`, each challenge query returns the entire challenge `w : W` of a
    label `(m, ρ)`, leaving no hidden oracle inputs (`ε_hid = 0`). In schemes where a
    predicate hashes unopened secrets (such as PQB), a label's challenge splits into:
    - a public challenge `w : W` (queried via `.pub (m, ρ)`), and
    - secret-indexed oracle values `f : U → Wh` (queried point-by-point via `.hid (m, ρ) u`).

    In a real signing round on `(H, k, w, f)`:
    - `used H k w : Set U` is the (possibly secret-dependent) subset of hidden-oracle inputs
      actually inspected by `search H k w f` (`search_congr`),
    - `vis (pk k) g w : Set U` is the subset of inputs computable from `(pk k, g, w)`,
    - the **hidden inputs** of the signing round are specifically
      `used H k w \ vis (pk k) g w` — inputs that the signer actually read during `search`
      and that are not revealed by `(pk k, g, w)`.

    A search simulator only needs to simulate `(g, w)` together with the visible slice
    `f|_{vis (pk k) g w}` (`SimulatableVis`). Querying an input `u ∉ used H k w` that the
    signer never read does *not* trigger `Bad_hid`: because `f` on `U \ (used ∪ vis)` is
    independent of `search H k w f` and of `f|_{vis}`, swapping `f` with an independent
    background table `f_bg` outside `used H k w ∪ vis (pk k) g w` is an exact involution
    preserving `search` (`swapOff_involutive`), leaving only `u ∈ used H k w \ vis (pk k) g w`
    distinguishable between the real round and the visible-only patched game (`patchVis`).

    Proof structure (matching Appendix F, reusing `Construction.step1_stopped`,
    `Construction.badUpto_uniform_bound`, `Construction.step3`, and `Construction.unboundedAdvantage`
    via `toConstruction` onto `W' = W × (U → Wh)`):
    1. **Step 1 & Step 3:** Inherited directly from `toConstruction` via `HiddenTree.toFull`.
    2. **Step 2 (involution + hidden-input resampling via `patchVis`):**
       - Swap `(f, f_bg)` outside `used H k w ∪ vis (pk k) g w` (`swapOff_involutive`),
         replacing `patch` by `patchUsed` with identical probability.
       - Compare `patchUsed` against `patchVis` (which uses `f` on `vis` and `f_bg` off `vis`):
         the adversary's second-phase execution is identical unless it queries some hidden input
         `u ∈ used H k w \ vis (pk k) g w` (`hidBad`).
       - Both `badHVis` and `hidBad` depend on `f` *only* on `vis (pk k) g w`, so
         `SimulatableVis` applies directly to their disjunction, yielding:
           `Pr[badH] ≤ Γ * (Adv_base(B₁) + Pr_sim[hidBad]) + (1 - θ)^T * Adv_base(B₂)`.
    3. **Finite-cap and unbounded `T → ∞` theorems:**
       - `unforgeable_hiding_uniform`: finite cap `T ≥ 1`, carrying `Γ * (Adv(B₁) + ε_hid) + (1 - θ)^T * Adv(B₂)`.
       - `unforgeable_hiding_unbounded`: unbounded `T → ∞` limit under `0 < θ`, eliminating `B₂`
         and yielding `Γ * (Adv(B₁) + ε_hid) + (Qc/θ + 1/θ²)/|R| + (Qc + 1)*α`.
       - `retry_compose_hiding_budgeted` and `retry_compose_hiding_unbounded_budgeted`:
         query-budgeted versions using `simReductionVis_within` and `botReductionVis_within`.
       - `ofConstruction`: embeds any ordinary `Script.Construction` with `U = Empty`, `ε_hid = 0`.
       - `HiddenToy`: non-vacuous PQB-style fixture with secret `k : Fin 2`, `used _ k _ = {k}`,
         `vis = ∅`, honest completeness (`honest_verifies`), `α = 1/2`, and exact
         `ε_hid = 1/2 ∈ (0, 1)` for a `Qc = 1` probing adversary.

    This module proves classical probability inequalities in `ℝ≥0∞` in the classical random-oracle
    model; computational hardness, quantum/QROM security, and Bitcoin Core Script interpreter
    equivalence remain explicitly open. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal Topology

/-! ## 1. Hidden-oracle strategies and constructions -/

/-- A deterministic strategy with access to the base oracle `H : X → V`, the public
    challenge oracle `chal : L → W`, and the point-queried hidden-input oracle
    `hchal : L → U → Wh`. -/
inductive HiddenStrategy (X V L W U Wh α : Type) where
  | done (out : α)
  | pub (l : L) (next : W → HiddenStrategy X V L W U Wh α)
  | hid (l : L) (u : U) (next : Wh → HiddenStrategy X V L W U Wh α)
  | hash (x : X) (next : V → HiddenStrategy X V L W U Wh α)

namespace HiddenStrategy
variable {X V L W U Wh α : Type}

/-- Evaluate a hidden-oracle strategy against `H` and combined challenge table
    `tab : L → W × (U → Wh)`. -/
def run (H : X → V) (tab : L → W × (U → Wh)) : HiddenStrategy X V L W U Wh α → α
  | .done out => out
  | .pub l next => run H tab (next (tab l).1)
  | .hid l u next => run H tab (next ((tab l).2 u))
  | .hash x next => run H tab (next (H x))

/-- All hidden-oracle queries `(l, u)` made along the execution path. -/
def hidQueries (H : X → V) (tab : L → W × (U → Wh)) :
    HiddenStrategy X V L W U Wh α → List (L × U)
  | .done _ => []
  | .pub l next => hidQueries H tab (next (tab l).1)
  | .hid l u next => (l, u) :: hidQueries H tab (next ((tab l).2 u))
  | .hash x next => hidQueries H tab (next (H x))

/-- Embed a `HiddenStrategy` into a standard `Script.Strategy` over the combined challenge
    type `W × (U → Wh)`. This projection preserves `run`, `labels`, challenge-query count,
    and `H`-query count, allowing direct reuse of Step 1 and Step 3. -/
def toFull : HiddenStrategy X V L W U Wh α → Strategy X V L (W × (U → Wh)) α
  | .done out => .done out
  | .pub l next => .chal l fun wf => (next wf.1).toFull
  | .hid l u next => .chal l fun wf => (next (wf.2 u)).toFull
  | .hash x next => .hash x fun v => (next v).toFull

theorem toFull_run (H : X → V) (tab : L → W × (U → Wh)) (s : HiddenStrategy X V L W U Wh α) :
    s.toFull.run H tab = s.run H tab := by
  induction s with
  | done out => rfl
  | pub l next ih => exact ih _
  | hid l u next ih => exact ih _
  | hash x next ih => exact ih _

/-- If two tables agree on all public values `(tab l).1` and on every hidden query `(l, u)`
    actually issued by `s` under `tab`, then `s` produces the same output and hidden-query
    trace under both tables. -/
theorem run_congr_hid (H : X → V) (tab tab' : L → W × (U → Wh))
    (s : HiddenStrategy X V L W U Wh α)
    (hpub : ∀ l, (tab' l).1 = (tab l).1)
    (hhid : ∀ q ∈ s.hidQueries H tab, (tab' q.1).2 q.2 = (tab q.1).2 q.2) :
    s.run H tab' = s.run H tab ∧ s.hidQueries H tab' = s.hidQueries H tab := by
  induction s with
  | done out => exact ⟨rfl, rfl⟩
  | pub l next ih =>
    have h1 := hpub l
    have hrec := ih (tab l).1 hhid
    simp only [run, hidQueries, h1]
    exact hrec
  | hid l u next ih =>
    have h1 : (tab' l).2 u = (tab l).2 u := hhid (l, u) (by simp [hidQueries])
    have hrec := ih ((tab l).2 u) (fun q hq => hhid q (by simp [hidQueries, hq]))
    simp only [run, hidQueries, h1]
    exact ⟨hrec.1, by rw [hrec.2]⟩
  | hash x next ih =>
    exact ih (H x) hhid

/-- Challenge-query budget `q` counting both `.pub` and `.hid` queries. -/
inductive Within (leaf : α → Nat → Prop) : HiddenStrategy X V L W U Wh α → Nat → Prop where
  | done (out : α) (q : Nat) : leaf out q → Within leaf (.done out) q
  | pub (l : L) (next : W → HiddenStrategy X V L W U Wh α) (q : Nat) :
      (∀ w, Within leaf (next w) q) → Within leaf (.pub l next) (q + 1)
  | hid (l : L) (u : U) (next : Wh → HiddenStrategy X V L W U Wh α) (q : Nat) :
      (∀ wh, Within leaf (next wh) q) → Within leaf (.hid l u next) (q + 1)
  | hash (x : X) (next : V → HiddenStrategy X V L W U Wh α) (q : Nat) :
      (∀ v, Within leaf (next v) q) → Within leaf (.hash x next) q

/-- `H`-query budget `q` (`pub` and `hid` queries are free). -/
inductive HashWithin (leaf : α → Nat → Prop) : HiddenStrategy X V L W U Wh α → Nat → Prop where
  | done (out : α) (q : Nat) : leaf out q → HashWithin leaf (.done out) q
  | pub (l : L) (next : W → HiddenStrategy X V L W U Wh α) (q : Nat) :
      (∀ w, HashWithin leaf (next w) q) → HashWithin leaf (.pub l next) q
  | hid (l : L) (u : U) (next : Wh → HiddenStrategy X V L W U Wh α) (q : Nat) :
      (∀ wh, HashWithin leaf (next wh) q) → HashWithin leaf (.hid l u next) q
  | hash (x : X) (next : V → HiddenStrategy X V L W U Wh α) (q : Nat) :
      (∀ v, HashWithin leaf (next v) q) → HashWithin leaf (.hash x next) (q + 1)

theorem toFull_within {leaf : α → Nat → Prop} {s : HiddenStrategy X V L W U Wh α} {q : Nat}
    (h : s.Within leaf q) : s.toFull.Within leaf q := by
  induction h with
  | done out q hl => exact .done out q hl
  | pub l next q _ ih => exact .chal l _ q fun wf => ih wf.1
  | hid l u next q _ ih => exact .chal l _ q fun wf => ih (wf.2 u)
  | hash x next q _ ih => exact .hash x _ q fun v => ih v

theorem toFull_hashWithin {leaf : α → Nat → Prop} {s : HiddenStrategy X V L W U Wh α} {q : Nat}
    (h : s.HashWithin leaf q) : s.toFull.HashWithin leaf q := by
  induction h with
  | done out q hl => exact .done out q hl
  | pub l next q _ ih => exact .chal l _ q fun wf => ih wf.1
  | hid l u next q _ ih => exact .chal l _ q fun wf => ih (wf.2 u)
  | hash x next q _ ih => exact .hash x _ q fun v => ih v

theorem hidQueries_length_le {leaf : α → Nat → Prop} (H : X → V) (tab : L → W × (U → Wh))
    {s : HiddenStrategy X V L W U Wh α} {q : Nat} (h : s.Within leaf q) :
    (s.hidQueries H tab).length ≤ q := by
  induction h with
  | done _ _ _ => simp [hidQueries]
  | pub _ _ _ _ ih => exact le_trans (ih _) (Nat.le_succ _)
  | hid _ _ _ _ _ ih =>
    simp only [hidQueries, List.length_cons]
    exact Nat.succ_le_succ (ih _)
  | hash _ _ _ _ ih => exact ih _

end HiddenStrategy

/-- First-phase outcome of a hidden-oracle adversary. -/
inductive HiddenMove (X V M R W U Wh G : Type) where
  | output (m : M) (ρ : R) (g : G)
  | request (m : M) (next : Option (R × G) → HiddenStrategy X V (M × R) W U Wh (M × R × G))

abbrev HiddenTree (X V M R W U Wh G : Type) :=
  HiddenStrategy X V (M × R) W U Wh (HiddenMove X V M R W U Wh G)

abbrev HiddenAdversary (X V P M R W U Wh G : Type) :=
  P → ProbComp (HiddenTree X V M R W U Wh G)

def HiddenMove.Within {X V M R W U Wh G : Type} : HiddenMove X V M R W U Wh G → Nat → Prop
  | .output _ _ _, _ => True
  | .request _ next, q => ∀ r, (next r).Within (fun _ _ => True) q

def HiddenMove.HashWithin {X V M R W U Wh G : Type} : HiddenMove X V M R W U Wh G → Nat → Prop
  | .output _ _ _, _ => True
  | .request _ next, q => ∀ r, (next r).HashWithin (fun _ _ => True) q

def HiddenTree.Within {X V M R W U Wh G : Type} (a : HiddenTree X V M R W U Wh G) (q : Nat) : Prop :=
  HiddenStrategy.Within HiddenMove.Within a q

def HiddenTree.HashWithin {X V M R W U Wh G : Type} (a : HiddenTree X V M R W U Wh G) (q : Nat) :
    Prop :=
  HiddenStrategy.HashWithin HiddenMove.HashWithin a q

def HiddenMove.toFull {X V M R W U Wh G : Type} :
    HiddenMove X V M R W U Wh G → Move X V M R (W × (U → Wh)) G
  | .output m ρ g => .output m ρ g
  | .request m next => .request m fun r => HiddenStrategy.toFull (next r)

def HiddenTree.toFull {X V M R W U Wh G : Type} (a : HiddenTree X V M R W U Wh G) :
    Tree X V M R (W × (U → Wh)) G :=
  match a with
  | .done mv => .done mv.toFull
  | .pub l next => .chal l fun wf => HiddenTree.toFull (next wf.1)
  | .hid l u next => .chal l fun wf => HiddenTree.toFull (next (wf.2 u))
  | .hash x next => .hash x fun v => HiddenTree.toFull (next v)

theorem HiddenTree.toFull_run {X V M R W U Wh G : Type} (H : X → V)
    (tab : M × R → W × (U → Wh)) (a : HiddenTree X V M R W U Wh G) :
    (HiddenTree.toFull a).run H tab = (a.run H tab).toFull := by
  induction a with
  | done mv => rfl
  | pub l next ih => exact ih _
  | hid l u next ih => exact ih _
  | hash x next ih => exact ih _

theorem HiddenTree.toFull_within {X V M R W U Wh G : Type} {a : HiddenTree X V M R W U Wh G}
    {q : Nat} (h : a.Within q) : (HiddenTree.toFull a).Within q := by
  unfold Tree.Within
  induction h with
  | done mv q hmv =>
    refine .done mv.toFull q ?_
    cases mv with
    | output m ρ g => trivial
    | request m next =>
      intro r
      exact HiddenStrategy.toFull_within (hmv r)
  | pub l next q _ ih => exact .chal l _ q fun wf => ih wf.1
  | hid l u next q _ ih => exact .chal l _ q fun wf => ih (wf.2 u)
  | hash x next q _ ih => exact .hash x _ q fun v => ih v

theorem HiddenTree.toFull_hashWithin {X V M R W U Wh G : Type} {a : HiddenTree X V M R W U Wh G}
    {q : Nat} (h : a.HashWithin q) : (HiddenTree.toFull a).HashWithin q := by
  unfold Tree.HashWithin
  induction h with
  | done mv q hmv =>
    refine .done mv.toFull q ?_
    cases mv with
    | output m ρ g => trivial
    | request m next =>
      intro r
      exact HiddenStrategy.toFull_hashWithin (hmv r)
  | pub l next q _ ih => exact .chal l _ q fun wf => ih wf.1
  | hid l u next q _ ih => exact .chal l _ q fun wf => ih (wf.2 u)
  | hash x next q _ ih => exact .hash x _ q fun v => ih v

/-- Lift a `HiddenAdversary` to a `Script.Adversary` over `W × (U → Wh)`. -/
def HiddenAdversary.toFull {X V P M R W U Wh G : Type}
    (adv : HiddenAdversary X V P M R W U Wh G) :
    Adversary X V P M R (W × (U → Wh)) G := fun p =>
  HiddenTree.toFull <$> adv p

/-! ## 2. `HiddenConstruction`, involution off `used ∪ vis`, and `SimulatableVis` -/

/-- Construction 2 generalized with hidden oracle inputs `U → Wh` (Paper Definition 5):
    - `used H k w : Set U` is the (possibly secret-dependent) subset of hidden-oracle inputs
      read by `search H k w f` (`search_congr`).
    - `vis p g w : Set U` is the subset of inputs computable from `(p, g, w)`.
    - The hidden inputs of a signing round are `used H k w \ vis (pk k) g w`.
    - `check_vis` records that public verification only inspects visible inputs `vis p g w`. -/
structure HiddenConstruction (X V K P N S : Type) (t : Nat) (W U Wh G : Type) where
  base : Malleable.Scheme X V K P N S t
  search : (X → V) → K → W → (U → Wh) → Option G
  used : (X → V) → K → W → Set U
  search_congr : ∀ H k w f₁ f₂, (∀ u ∈ used H k w, f₁ u = f₂ u) →
    search H k w f₁ = search H k w f₂
  baseOf : G → (Fin t → N) × (Fin t → S)
  vis : P → G → W → Set U
  check : P → W → (U → Wh) → G → Bool
  check_vis : ∀ p w f₁ f₂ g, (∀ u ∈ vis p g w, f₁ u = f₂ u) → check p w f₁ g = check p w f₂ g
  search_sign : ∀ H k w f g, search H k w f = some g →
    (baseOf g).2 = fun i => base.sign H k i ((baseOf g).1 i)

namespace HiddenConstruction
variable {X V K P N S M R W U Wh G : Type} {t T : Nat}
variable (hc : HiddenConstruction X V K P N S t W U Wh G)

/-- Forget the visible/hidden split to obtain a standard `Script.Construction` over the
    combined challenge space `W × (U → Wh)`. Used to inherit Step 1, Step 3, and the
    unbounded stopping-time semantics without duplication. -/
def toConstruction : Construction X V K P N S t (W × (U → Wh)) G where
  base := hc.base
  search H k wf := hc.search H k wf.1 wf.2
  baseOf := hc.baseOf
  check p wf g := hc.check p wf.1 wf.2 g
  search_sign H k wf g h := hc.search_sign H k wf.1 wf.2 g h

/-- Coordinates retained from `f` (rather than swapped with an independent background `f_bg`):
    `used H k w ∪ vis (pk k) g w` when `search H k w f = some g`, and `used H k w` otherwise. -/
def keepSet (H : X → V) (k : K) (w : W) (f : U → Wh) : Set U :=
  hc.used H k w ∪ match hc.search H k w f with
    | none => ∅
    | some g => hc.vis (hc.base.pk k) g w

/-- Coordinate-swap involution on `(U → Wh) × (U → Wh)`: leaves `(f, f_bg)` intact on
    `keepSet H k w f` and swaps `f u ↔ f_bg u` on all unused, non-visible inputs
    `u ∉ keepSet H k w f`. -/
noncomputable def swapOff (H : X → V) (k : K) (w : W) (p : (U → Wh) × (U → Wh)) :
    (U → Wh) × (U → Wh) :=
  open Classical in
  (fun u => if u ∈ hc.keepSet H k w p.1 then p.1 u else p.2 u,
   fun u => if u ∈ hc.keepSet H k w p.1 then p.2 u else p.1 u)

theorem swapOff_search (H : X → V) (k : K) (w : W) (p : (U → Wh) × (U → Wh)) :
    hc.search H k w (hc.swapOff H k w p).1 = hc.search H k w p.1 := by
  classical
  refine hc.search_congr H k w _ _ fun u hu => ?_
  have hmem : u ∈ hc.keepSet H k w p.1 := Or.inl hu
  simp [swapOff, hmem]

theorem swapOff_keepSet (H : X → V) (k : K) (w : W) (p : (U → Wh) × (U → Wh)) :
    hc.keepSet H k w (hc.swapOff H k w p).1 = hc.keepSet H k w p.1 := by
  unfold keepSet
  rw [hc.swapOff_search]

theorem swapOff_involutive (H : X → V) (k : K) (w : W) :
    Function.Involutive (hc.swapOff H k w) := by
  classical
  intro p
  have hks := hc.swapOff_keepSet H k w p
  refine Prod.ext (funext fun u => ?_) (funext fun u => ?_)
  · change (if u ∈ hc.keepSet H k w (hc.swapOff H k w p).1 then (hc.swapOff H k w p).1 u else (hc.swapOff H k w p).2 u) = p.1 u
    rw [hks]
    dsimp only [swapOff]
    by_cases hu : u ∈ hc.keepSet H k w p.1 <;> simp [hu]
  · change (if u ∈ hc.keepSet H k w (hc.swapOff H k w p).1 then (hc.swapOff H k w p).2 u else (hc.swapOff H k w p).1 u) = p.2 u
    rw [hks]
    dsimp only [swapOff]
    by_cases hu : u ∈ hc.keepSet H k w p.1 <;> simp [hu]

theorem swapOff_bijective (H : X → V) (k : K) (w : W) :
    Function.Bijective (hc.swapOff H k w) :=
  (hc.swapOff_involutive H k w).bijective

/-- Visible-only patching at `(m, ρ)`: patches the public challenge `w` and the hidden-oracle
    entries on `vis (pk k) g w`, while filling every `u ∉ vis (pk k) g w` from an independent
    uniform slice `f_bg : U → Wh`. -/
noncomputable def patchVis [DecidableEq M] [DecidableEq R] (p : P)
    (tab : M × R → W × (U → Wh)) (f_bg : U → Wh) (m : M) :
    Option (R × G × (W × (U → Wh))) → M × R → W × (U → Wh)
  | none => tab
  | some (ρ, g, wf) =>
    open Classical in
    Function.update tab (m, ρ)
      (wf.1, fun u => if u ∈ hc.vis p g wf.1 then wf.2 u else f_bg u)

/-- Intermediate patching at `(m, ρ)` after `swapOff`: uses `wf.2` on
    `used H k wf.1 ∪ vis (pk k) g wf.1` and `f_bg` outside that set. Differs from `patchVis`
    **only** on the true hidden-input set `used H k wf.1 \ vis (pk k) g wf.1`. -/
noncomputable def patchUsed [DecidableEq M] [DecidableEq R] (H : X → V) (k : K)
    (tab : M × R → W × (U → Wh)) (f_bg : U → Wh) (m : M) :
    Option (R × G × (W × (U → Wh))) → M × R → W × (U → Wh)
  | none => tab
  | some (ρ, g, wf) =>
    open Classical in
    Function.update tab (m, ρ)
      (wf.1, fun u => if u ∈ hc.used H k wf.1 ∪ hc.vis (hc.base.pk k) g wf.1
                      then wf.2 u else f_bg u)

/-- An event `E` on `(g, (w, f))` is visible-invariant under `p` if it depends on `f` only
    on `vis p g w`. -/
def VisInvariant (p : P) (E : Set (G × (W × (U → Wh)))) : Prop :=
  ∀ g w f₁ f₂, (∀ u ∈ hc.vis p g w, f₁ u = f₂ u) → ((g, (w, f₁)) ∈ E ↔ (g, (w, f₂)) ∈ E)

/-- **Definition 5 (with hidden inputs):** the search is `Γ`-simulatable on visible outcomes.
    Unlike `Construction.Simulatable`, `dominates` is only required for visible-invariant
    events `E` (events that depend on `f` only through `vis (pk k) g w`). -/
structure SimulatableVis [SampleableType W] [SampleableType (U → Wh)]
    (sim : Simulator X V P N S t G (W × (U → Wh))) (Γ : ℝ≥0∞) : Prop where
  requests : ∀ H k, ∀ s ∈ support (sim (hc.base.pk k)),
    ∃ g wf, s.run hc.base H k Requests.empty = some ((g, wf), hc.toConstruction.full g)
  dominates : ∀ H k (E : Set (G × (W × (U → Wh)))),
    hc.VisInvariant (hc.base.pk k) E →
    Pr{let wf ← $ᵗ (W × (U → Wh))}[∃ g, hc.search H k wf.1 wf.2 = some g ∧ (g, wf) ∈ E] ≤
      Γ * Pr{let wf ← $ᵗ (W × (U → Wh))}[(hc.search H k wf.1 wf.2).isSome] *
        Pr{let s ← sim (hc.base.pk k)}[∃ o ∈ hc.toConstruction.simOut H k s, o ∈ E]

/-- `Bad_hid` in the visible-patched game (Definition 5 / Appendix F): after receiving a signing
    reply `(ρ, g)` on `m`, the adversary queries the hidden-input oracle at `((m, ρ), u)` for
    some **hidden input** `u ∈ used H k w \ vis (pk k) g w` — i.e., an input actually inspected
    by `search` that is not visible from `(pk k, g, w)`. -/
def hidBad [DecidableEq M] [DecidableEq R] (H : X → V) (tab : M × R → W × (U → Wh))
    (f_bg : U → Wh) (k : K) (a : HiddenTree X V M R W U Wh G)
    (r : Option (R × G × (W × (U → Wh)))) : Prop :=
  match a.run H tab, r with
  | .request m next, some (ρ, g, wf) =>
    ∃ u, ((m, ρ), u) ∈ (next (some (ρ, g))).hidQueries H
        (hc.patchVis (hc.base.pk k) tab f_bg m (some (ρ, g, wf))) ∧
      u ∈ hc.used H k wf.1 ∧
      u ∉ hc.vis (hc.base.pk k) g wf.1
  | _, _ => False

/-- `Bad_H` evaluated under `patchVis` (with all non-visible inputs answered from `f_bg`). -/
def badHVis [DecidableEq M] [DecidableEq R] (H : X → V) (tab : M × R → W × (U → Wh))
    (f_bg : U → Wh) (k : K) (a : HiddenTree X V M R W U Wh G)
    (r : Option (R × G × (W × (U → Wh)))) : Prop :=
  match a.run H tab with
  | .output _ _ g => hc.base.verify H (hc.base.pk k) (hc.baseOf g).1 (hc.baseOf g).2 = true
  | .request m next =>
    let out := (next (pub r)).run H (hc.patchVis (hc.base.pk k) tab f_bg m r)
    hc.base.verify H (hc.base.pk k) (hc.baseOf out.2.2).1 (hc.baseOf out.2.2).2 = true ∧
      hc.baseOf out.2.2 ∉ hc.base.mall H (hc.base.pk k) (hc.toConstruction.released r)

/-- `Bad_H` evaluated under `patchUsed` (after swapping unused non-visible coordinates with `f_bg`). -/
def badHUsed [DecidableEq M] [DecidableEq R] (H : X → V) (tab : M × R → W × (U → Wh))
    (f_bg : U → Wh) (k : K) (a : HiddenTree X V M R W U Wh G)
    (r : Option (R × G × (W × (U → Wh)))) : Prop :=
  match a.run H tab with
  | .output _ _ g => hc.base.verify H (hc.base.pk k) (hc.baseOf g).1 (hc.baseOf g).2 = true
  | .request m next =>
    let out := (next (pub r)).run H (hc.patchUsed H k tab f_bg m r)
    hc.base.verify H (hc.base.pk k) (hc.baseOf out.2.2).1 (hc.baseOf out.2.2).2 = true ∧
      hc.baseOf out.2.2 ∉ hc.base.mall H (hc.base.pk k) (hc.toConstruction.released r)

/-- Key resampling lemma (Appendix F): `patchUsed` and `patchVis` differ *only* on
    `used H k w \ vis (pk k) g w`, so `badHUsed` implies `badHVis ∨ hidBad`. -/
theorem badHUsed_imp_badHVis_or_hidBad [DecidableEq M] [DecidableEq R]
    (H : X → V) (tab : M × R → W × (U → Wh)) (f_bg : U → Wh) (k : K)
    (a : HiddenTree X V M R W U Wh G) (r : Option (R × G × (W × (U → Wh))))
    (h : hc.badHUsed H tab f_bg k a r) :
    hc.badHVis H tab f_bg k a r ∨ hc.hidBad H tab f_bg k a r := by
  by_cases hhid : hc.hidBad H tab f_bg k a r
  · exact Or.inr hhid
  · left
    unfold badHUsed at h
    unfold badHVis
    cases hp : a.run H tab with
    | output m ρ g =>
      simpa only [hp] using h
    | request m next =>
      simp only [hp] at h ⊢
      cases r with
      | none =>
        simp only [patchVis, patchUsed, pub, Option.map_none] at h ⊢
        exact h
      | some rgw =>
        rcases rgw with ⟨ρ, g, w, f⟩
        unfold hidBad at hhid
        simp only [hp, not_exists, not_and, not_not] at hhid
        have hpub : ∀ l, (hc.patchUsed H k tab f_bg m (some (ρ, g, w, f)) l).1 =
            (hc.patchVis (hc.base.pk k) tab f_bg m (some (ρ, g, w, f)) l).1 := by
          intro l
          by_cases hl : l = (m, ρ)
          · subst hl; simp [patchUsed, patchVis]
          · simp [patchUsed, patchVis, Function.update_of_ne hl]
        have hhq : ∀ q ∈ (next (some (ρ, g))).hidQueries H
              (hc.patchVis (hc.base.pk k) tab f_bg m (some (ρ, g, w, f))),
            (hc.patchUsed H k tab f_bg m (some (ρ, g, w, f)) q.1).2 q.2 =
              (hc.patchVis (hc.base.pk k) tab f_bg m (some (ρ, g, w, f)) q.1).2 q.2 := by
          intro q hq
          by_cases hl : q.1 = (m, ρ)
          · rw [hl]
            by_cases hvis : q.2 ∈ hc.vis (hc.base.pk k) g w
            · have hunion : q.2 ∈ hc.used H k w ∪ hc.vis (hc.base.pk k) g w := Or.inr hvis
              simp [patchUsed, patchVis, hvis, hunion]
            · have hnotused : q.2 ∉ hc.used H k w := fun hused =>
                hvis (hhid q.2 (by rw [← hl]; exact hq) hused)
              have hnotunion : q.2 ∉ hc.used H k w ∪ hc.vis (hc.base.pk k) g w := by
                rintro (h1 | h2)
                · exact hnotused h1
                · exact hvis h2
              simp [patchUsed, patchVis, hvis, hnotunion]
          · simp [patchUsed, patchVis, Function.update_of_ne hl]
        have hcongr := HiddenStrategy.run_congr_hid H
          (hc.patchVis (hc.base.pk k) tab f_bg m (some (ρ, g, w, f)))
          (hc.patchUsed H k tab f_bg m (some (ρ, g, w, f)))
          (next (some (ρ, g))) hpub hhq
        simp only [pub, Option.map_some] at h ⊢
        rw [← hcongr.1]
        exact h

/-- When `search H k w f = some g`, patching with `(w, (swapOff H k w (f, f_bg)).1)` coincides
    with `patchUsed H k tab f_bg m (some (ρ, g, (w, f)))`. -/
private theorem badH_swapOff_eq_badHUsed [DecidableEq M] [DecidableEq R]
    (H : X → V) (tab : M × R → W × (U → Wh)) (f_bg : U → Wh) (k : K)
    (a : HiddenTree X V M R W U Wh G) (ρ : R) (g : G) (w : W) (f : U → Wh)
    (hsearch : hc.search H k w f = some g) :
    hc.toConstruction.badH H tab k a.toFull (some (ρ, g, (w, (hc.swapOff H k w (f, f_bg)).1))) ↔
      hc.badHUsed H tab f_bg k a (some (ρ, g, (w, f))) := by
  classical
  unfold Construction.badH badHUsed
  rw [HiddenTree.toFull_run]
  cases hp : a.run H tab with
  | output m ρ' g' => simp [HiddenMove.toFull, toConstruction]
  | request m next =>
    simp only [HiddenMove.toFull, HiddenStrategy.toFull_run, pub, Option.map_some,
      Construction.released]
    have htab : patch tab m (some (ρ, g, (w, (hc.swapOff H k w (f, f_bg)).1))) =
        hc.patchUsed H k tab f_bg m (some (ρ, g, (w, f))) := by
      unfold patch patchUsed swapOff keepSet
      simp only [hsearch]
    rw [htab]
    exact Iff.rfl

/-- The visible-patched base adversary `B₁` for `HiddenConstruction`: patches `tab (m, ρ)`
    only on `vis (pk k) g w` and fills all non-visible coordinates from an independent uniform
    slice `f_bg`. -/
noncomputable def simTreeVis [DecidableEq M] [DecidableEq R] (p : P)
    (tab : M × R → W × (U → Wh)) (f_bg : U → Wh) (ρ : R)
    (s : SimTree X V N S t (G × (W × (U → Wh))))
    (a : HiddenTree X V M R W U Wh G) : Malleable.Tree X V N S t :=
  a.toFull.toBase tab fun
    | .output m ρ' g => hc.toConstruction.outTree (m, ρ', g)
    | .request m next => s.toBase fun o =>
        (next (some (ρ, o.1))).toBase
          (hc.patchVis p tab f_bg m (some (ρ, o.1, o.2)))
          hc.toConstruction.outTree

/-- The base adversary `B₁` for `HiddenConstruction`. -/
noncomputable def simReductionVis [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R]
    [SampleableType W] [SampleableType (U → Wh)] [SampleableType R]
    (sim : Simulator X V P N S t G (W × (U → Wh)))
    (adv : HiddenAdversary X V P M R W U Wh G) : Malleable.Adversary X V P N S t := fun p => do
  let a ← adv p
  let tab ← $ᵗ (M × R → W × (U → Wh))
  let f_bg ← $ᵗ (U → Wh)
  let ρ ← $ᵗ R
  let s ← sim p
  return hc.simTreeVis p tab f_bg ρ s a

/-- The timeout base adversary `B₂` for `HiddenConstruction`. -/
noncomputable def botReductionVis [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R]
    [SampleableType W] [SampleableType (U → Wh)]
    (adv : HiddenAdversary X V P M R W U Wh G) : Malleable.Adversary X V P N S t :=
  hc.toConstruction.botReduction adv.toFull

theorem simTreeVis_within [DecidableEq M] [DecidableEq R] (p : P)
    (tab : M × R → W × (U → Wh)) (f_bg : U → Wh) (ρ : R)
    (s : SimTree X V N S t (G × (W × (U → Wh))))
    (a : HiddenTree X V M R W U Wh G) (Qh Qs : Nat)
    (ha : a.HashWithin Qh) (hs : s.Within Qs) :
    (hc.simTreeVis p tab f_bg ρ s a).Within (Qh + Qs) := by
  refine Strategy.toBase_within tab _ Move.HashWithin Qs ?_ (HiddenTree.toFull a) Qh
    (HiddenTree.toFull_hashWithin ha)
  intro out q hout
  cases out with
  | output m ρ' g => exact Malleable.Tree.Within.done _ _ _
  | request m next =>
    rw [Nat.add_comm]
    refine SimTree.toBase_within _ q (fun o => ?_) s Qs hs
    exact Strategy.toBase_within _ _ (fun _ _ => True) 0
      (fun _ _ _ => Malleable.Tree.Within.done _ _ _) _ q (hout _)

theorem simReductionVis_within [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R]
    [SampleableType W] [SampleableType (U → Wh)] [SampleableType R]
    (sim : Simulator X V P N S t G (W × (U → Wh)))
    (adv : HiddenAdversary X V P M R W U Wh G) (Qh Qs : Nat)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.HashWithin Qh)
    (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs) :
    ∀ p, ∀ b ∈ support (hc.simReductionVis sim adv p), b.Within (Qh + Qs) := by
  intro p b hb
  simp only [simReductionVis, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨a, ha, tab, -, f_bg, -, ρ, -, s, hs, rfl⟩ := hb
  exact hc.simTreeVis_within p tab f_bg ρ s a Qh Qs (hadv p a ha) (hsim p s hs)

theorem botReductionVis_within [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R]
    [SampleableType W] [SampleableType (U → Wh)]
    (adv : HiddenAdversary X V P M R W U Wh G) (Qh : Nat)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.HashWithin Qh) :
    ∀ p, ∀ b ∈ support (hc.botReductionVis adv p), b.Within Qh := by
  refine hc.toConstruction.botReduction_within adv.toFull Qh fun p a' ha' => ?_
  simp only [HiddenAdversary.toFull, map_eq_pure_bind, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at ha'
  obtain ⟨a, ha, rfl⟩ := ha'
  exact HiddenTree.toFull_hashWithin (hadv p a ha)

theorem wins_simTreeVis [DecidableEq M] [DecidableEq R] (H : X → V) (k : K)
    (tab : M × R → W × (U → Wh)) (f_bg : U → Wh) (ρ : R)
    (s : SimTree X V N S t (G × (W × (U → Wh))))
    (a : HiddenTree X V M R W U Wh G) (g : G) (wf : W × (U → Wh))
    (hs : s.run hc.base H k Requests.empty = some ((g, wf), hc.toConstruction.full g))
    (h : hc.badHVis H tab f_bg k a (some (ρ, g, wf))) :
    Malleable.wins hc.base H k (hc.simTreeVis (hc.base.pk k) tab f_bg ρ s a) := by
  unfold badHVis at h
  unfold Malleable.wins simTreeVis
  rw [Strategy.run_toBase, HiddenTree.toFull_run]
  cases hp : a.run H tab with
  | output m ρ' g' =>
    simp only [hp] at h
    exact ⟨_, _, _, rfl, h, by rw [hc.base.mall_empty]; exact Set.notMem_empty _⟩
  | request m next =>
    simp only [hp, pub, Option.map_some] at h
    simp only [HiddenMove.toFull, SimTree.run_toBase, hs, Option.bind_some,
      Strategy.run_toBase, HiddenStrategy.toFull_run]
    exact ⟨_, _, _, rfl, h.1, h.2⟩

/-- **Simulated hidden-input query probability** (`Pr_sim[Bad_hid]`): the probability in the
    simulated game (with real key `k` and visible-only patched table `patchVis`) that the
    adversary queries `hchal ((m, ρ), u)` at a hidden input `u ∈ used H k w \ vis (pk k) g w`
    actually read by `search` and not visible from `(pk k, g, w)` (Definition 5, `ε_hid`). -/
noncomputable def hidAdvantage [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R]
    [SampleableType W] [SampleableType (U → Wh)] [SampleableType R]
    (sim : Simulator X V P N S t G (W × (U → Wh)))
    (adv : HiddenAdversary X V P M R W U Wh G) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (X → V); let k ← hc.base.keygen H; let a ← adv (hc.base.pk k);
     let tab ← $ᵗ (M × R → W × (U → Wh)); let f_bg ← $ᵗ (U → Wh);
     let ρ ← $ᵗ R; let s ← sim (hc.base.pk k)}[
    ∃ o ∈ hc.toConstruction.simOut H k s, hc.hidBad H tab f_bg k a (some (ρ, o.1, o.2))]

private theorem patchVis_congr [DecidableEq M] [DecidableEq R] (p : P)
    (tab : M × R → W × (U → Wh)) (f_bg : U → Wh) (m : M) (ρ : R) (g : G) (w : W)
    (f₁ f₂ : U → Wh) (hf : ∀ u ∈ hc.vis p g w, f₁ u = f₂ u) :
    hc.patchVis p tab f_bg m (some (ρ, g, (w, f₁))) =
      hc.patchVis p tab f_bg m (some (ρ, g, (w, f₂))) := by
  classical
  unfold patchVis
  dsimp only
  have hfun : (fun u : U => if u ∈ hc.vis p g w then f₁ u else f_bg u) =
      (fun u : U => if u ∈ hc.vis p g w then f₂ u else f_bg u) := by
    funext u
    by_cases hu : u ∈ hc.vis p g w
    · simp [hu, hf u hu]
    · simp [hu]
  rw [hfun]

/-- Single-round hiding dominance lemma: swapping `(f, f_bg)` outside `used ∪ vis` via the
    exact involution `swapOff`, splitting into `badHVis ∨ hidBad`, and applying `SimulatableVis`. -/
theorem single_round_hiding_le [DecidableEq M] [DecidableEq R]
    [SampleableType W] [SampleableType (U → Wh)] [SampleableType R]
    (sim : Simulator X V P N S t G (W × (U → Wh))) (Γ : ℝ≥0∞)
    (hΓ : hc.SimulatableVis sim Γ) (H : X → V) (k : K)
    (a : HiddenTree X V M R W U Wh G) (tab : M × R → W × (U → Wh)) :
    Pr{let x ← $ᵗ (R × (W × (U → Wh)))}[
        ∃ g, hc.search H k x.2.1 x.2.2 = some g ∧
          hc.toConstruction.badH H tab k a.toFull (some (x.1, g, x.2))] ≤
      Γ * Pr{let wf ← $ᵗ (W × (U → Wh))}[(hc.search H k wf.1 wf.2).isSome] *
        (Pr{let f_bg ← $ᵗ (U → Wh); let ρ ← $ᵗ R; let s ← sim (hc.base.pk k)}[
            Malleable.wins hc.base H k (hc.simTreeVis (hc.base.pk k) tab f_bg ρ s a)] +
         Pr{let f_bg ← $ᵗ (U → Wh); let ρ ← $ᵗ R; let s ← sim (hc.base.pk k)}[
            ∃ o ∈ hc.toConstruction.simOut H k s,
              hc.hidBad H tab f_bg k a (some (ρ, o.1, o.2))]) := by
  classical
  -- Step A: introduce independent `f_bg` and apply the involution `swapOff H k w` on `(f, f_bg)`:
  have hswap :
      Pr{let x ← $ᵗ (R × (W × (U → Wh)))}[
        ∃ g, hc.search H k x.2.1 x.2.2 = some g ∧
          hc.toConstruction.badH H tab k a.toFull (some (x.1, g, x.2))] =
      Pr{let f_bg ← $ᵗ (U → Wh); let ρ ← $ᵗ R; let wf ← $ᵗ (W × (U → Wh))}[
        ∃ g, hc.search H k wf.1 wf.2 = some g ∧
          hc.badHUsed H tab f_bg k a (some (ρ, g, wf))] := by
    rw [SampleableType.prEvent_uniformSample_prod]
    have hinner : ∀ ρ : R,
        Pr{let wf ← $ᵗ (W × (U → Wh))}[
          ∃ g, hc.search H k wf.1 wf.2 = some g ∧
            hc.toConstruction.badH H tab k a.toFull (some (ρ, g, wf))] =
        Pr{let f_bg ← $ᵗ (U → Wh); let wf ← $ᵗ (W × (U → Wh))}[
          ∃ g, hc.search H k wf.1 wf.2 = some g ∧
            hc.badHUsed H tab f_bg k a (some (ρ, g, wf))] := by
      intro ρ
      rw [SampleableType.prEvent_uniformSample_prod]
      have h1 : Pr{let w ← $ᵗ W; let f ← $ᵗ (U → Wh)}[
            ∃ g, hc.search H k w f = some g ∧
              hc.toConstruction.badH H tab k a.toFull (some (ρ, g, (w, f)))] =
          Pr{let w ← $ᵗ W; let f ← $ᵗ (U → Wh); let f_bg ← $ᵗ (U → Wh)}[
            ∃ g, hc.search H k w f = some g ∧
              hc.badHUsed H tab f_bg k a (some (ρ, g, (w, f)))] := by
        refine prEvent_bind_congr' _ _ _ fun w => ?_
        have hdummy : Pr{let f ← $ᵗ (U → Wh)}[
              ∃ g, hc.search H k w f = some g ∧
                hc.toConstruction.badH H tab k a.toFull (some (ρ, g, (w, f)))] =
            Pr{let p ← $ᵗ ((U → Wh) × (U → Wh))}[
              ∃ g, hc.search H k w p.1 = some g ∧
                hc.toConstruction.badH H tab k a.toFull (some (ρ, g, (w, p.1)))] :=
          (SampleableType.prEvent_uniformSample_fst (α := U → Wh) (β := U → Wh) _).symm
        rw [hdummy]
        have hbij : Function.Bijective (Function.uncurry fun (f f_bg : U → Wh) =>
            hc.swapOff H k w (f, f_bg)) := hc.swapOff_bijective H k w
        rw [← SampleableType.prEvent_uniformSample_pair_of_bijective hbij
          (fun p => ∃ g, hc.search H k w p.1 = some g ∧
            hc.toConstruction.badH H tab k a.toFull (some (ρ, g, (w, p.1))))]
        refine prEvent_bind_congr' _ _ _ fun f => prEvent_congr _ _ _ fun f_bg => ?_
        refine exists_congr fun g => ?_
        rw [hc.swapOff_search H k w (f, f_bg)]
        exact and_congr_right fun hsearch =>
          hc.badH_swapOff_eq_badHUsed H tab f_bg k a ρ g w f hsearch
      rw [h1]
      -- Commute `f_bg` to the front and re-pair `(w, f)`:
      calc Pr{let w ← $ᵗ W; let f ← $ᵗ (U → Wh); let f_bg ← $ᵗ (U → Wh)}[
            ∃ g, hc.search H k w f = some g ∧
              hc.badHUsed H tab f_bg k a (some (ρ, g, (w, f)))]
        _ = Pr{let w ← $ᵗ W; let f_bg ← $ᵗ (U → Wh); let f ← $ᵗ (U → Wh)}[
            ∃ g, hc.search H k w f = some g ∧
              hc.badHUsed H tab f_bg k a (some (ρ, g, (w, f)))] :=
          prEvent_bind_congr' _ _ _ fun w => by
            have hsw := prEvent_swap ($ᵗ (U → Wh)) ($ᵗ (U → Wh))
              (fun f f_bg => pure (∃ g, hc.search H k w f = some g ∧
                hc.badHUsed H tab f_bg k a (some (ρ, g, (w, f)))))
            simpa only [prEvent_norm] using hsw
        _ = Pr{let f_bg ← $ᵗ (U → Wh); let w ← $ᵗ W; let f ← $ᵗ (U → Wh)}[
            ∃ g, hc.search H k w f = some g ∧
              hc.badHUsed H tab f_bg k a (some (ρ, g, (w, f)))] := by
          have hsw := prEvent_swap ($ᵗ W) ($ᵗ (U → Wh))
            (fun w f_bg => (fun f => ∃ g, hc.search H k w f = some g ∧
              hc.badHUsed H tab f_bg k a (some (ρ, g, (w, f)))) <$> ($ᵗ (U → Wh)))
          simpa only [prEvent_norm] using hsw
        _ = Pr{let f_bg ← $ᵗ (U → Wh); let wf ← $ᵗ (W × (U → Wh))}[
            ∃ g, hc.search H k wf.1 wf.2 = some g ∧
              hc.badHUsed H tab f_bg k a (some (ρ, g, wf))] :=
          prEvent_bind_congr' _ _ _ fun f_bg =>
            (SampleableType.prEvent_uniformSample_prod
              (fun wf : W × (U → Wh) => ∃ g, hc.search H k wf.1 wf.2 = some g ∧
                hc.badHUsed H tab f_bg k a (some (ρ, g, wf)))).symm
    rw [prEvent_bind_congr' _ _ _ hinner]
    have hsw := prEvent_swap ($ᵗ R) ($ᵗ (U → Wh))
      (fun ρ f_bg => (fun wf => ∃ g, hc.search H k wf.1 wf.2 = some g ∧
        hc.badHUsed H tab f_bg k a (some (ρ, g, wf))) <$> ($ᵗ (W × (U → Wh))))
    simpa only [prEvent_norm] using hsw
  -- Step B: apply `badHUsed_imp_badHVis_or_hidBad` and `SimulatableVis` for each `(f_bg, ρ)`:
  rw [hswap]
  set θr := Pr{let wf ← $ᵗ (W × (U → Wh))}[(hc.search H k wf.1 wf.2).isSome]
  have hdom :
      Pr{let f_bg ← $ᵗ (U → Wh); let ρ ← $ᵗ R; let wf ← $ᵗ (W × (U → Wh))}[
        ∃ g, hc.search H k wf.1 wf.2 = some g ∧
          hc.badHUsed H tab f_bg k a (some (ρ, g, wf))] ≤
      Γ * θr *
        Pr{let f_bg ← $ᵗ (U → Wh); let ρ ← $ᵗ R; let s ← sim (hc.base.pk k)}[
          Malleable.wins hc.base H k (hc.simTreeVis (hc.base.pk k) tab f_bg ρ s a) ∨
          ∃ o ∈ hc.toConstruction.simOut H k s,
            hc.hidBad H tab f_bg k a (some (ρ, o.1, o.2))] := by
    refine prEvent_bind_le_const_mul _ _ _ _ fun f_bg _ =>
      prEvent_bind_le_const_mul _ _ _ _ fun ρ _ => ?_
    let E (o : G × (W × (U → Wh))) : Prop :=
      hc.badHVis H tab f_bg k a (some (ρ, o.1, o.2)) ∨
      hc.hidBad H tab f_bg k a (some (ρ, o.1, o.2))
    have hvis : hc.VisInvariant (hc.base.pk k) {o | E o} := by
      intro g w f₁ f₂ hf
      simp only [Set.mem_ofPred_eq, E, badHVis, hidBad]
      cases a.run H tab with
      | output _ _ _ => rfl
      | request m next =>
        dsimp only
        rw [hc.patchVis_congr (hc.base.pk k) tab f_bg m ρ g w f₁ f₂ hf]
        simp only [pub, Construction.released, Option.map_some]
    have h1 : Pr{let wf ← $ᵗ (W × (U → Wh))}[
          ∃ g, hc.search H k wf.1 wf.2 = some g ∧
            hc.badHUsed H tab f_bg k a (some (ρ, g, wf))] ≤
        Pr{let wf ← $ᵗ (W × (U → Wh))}[
          ∃ g, hc.search H k wf.1 wf.2 = some g ∧ (g, wf) ∈ {o | E o}] :=
      prEvent_mono _ _ _ fun wf ⟨g, hg, hused⟩ =>
        ⟨g, hg, hc.badHUsed_imp_badHVis_or_hidBad H tab f_bg k a _ hused⟩
    refine h1.trans ((hΓ.dominates H k {o | E o} hvis).trans ?_)
    gcongr
    refine prEvent_mono_of_support _ _ _ fun s hs ⟨o, ho, hE⟩ => ?_
    obtain ⟨g, wf, hrun⟩ := hΓ.requests H k s hs
    have ho' : Option.map Prod.fst (s.run hc.base H k Requests.empty) = some o := ho
    rw [hrun, Option.map_some] at ho'
    cases Option.some.inj ho'
    rcases hE with hbv | hhb
    · exact Or.inl (hc.wins_simTreeVis H k tab f_bg ρ s a g wf hrun hbv)
    · exact Or.inr ⟨(g, wf), by simp [Construction.simOut, toConstruction, hrun], hhb⟩
  refine hdom.trans ?_
  gcongr
  have hor := prEvent_or_le
    (do let f_bg ← $ᵗ (U → Wh); let ρ ← $ᵗ R; let s ← sim (hc.base.pk k); pure (f_bg, ρ, s) : ProbComp _)
    (fun z => Malleable.wins hc.base H k (hc.simTreeVis (hc.base.pk k) tab z.1 z.2.1 z.2.2 a))
    (fun z => ∃ o ∈ hc.toConstruction.simOut H k z.2.2,
      hc.hidBad H tab z.1 k a (some (z.2.1, o.1, o.2)))
  simpa only [prEvent_norm] using hor

/-- Step 2 with hidden oracle inputs (`used \ vis`) and exponential timeout decay `(1 - θ)^T`. -/
theorem step2_decay_hiding [DecidableEq M] [DecidableEq R]
    [SampleableType W] [SampleableType (U → Wh)] [SampleableType R]
    (sim : Simulator X V P N S t G (W × (U → Wh))) (Γ θ : ℝ≥0∞)
    (hΓ : hc.SimulatableVis sim Γ) (H : X → V) (k : K)
    (hθ : θ ≤ Pr{let wf ← $ᵗ (W × (U → Wh))}[(hc.search H k wf.1 wf.2).isSome])
    (a : HiddenTree X V M R W U Wh G) (tab : M × R → W × (U → Wh)) (T : Nat) :
    Pr{let rs ← $ᵗ (Fin T → R × (W × (U → Wh)))}[
        hc.toConstruction.badH H tab k a.toFull (hc.toConstruction.rounds H k (List.ofFn rs))] ≤
      Γ * (Pr{let f_bg ← $ᵗ (U → Wh); let ρ ← $ᵗ R; let s ← sim (hc.base.pk k)}[
            Malleable.wins hc.base H k (hc.simTreeVis (hc.base.pk k) tab f_bg ρ s a)] +
           Pr{let f_bg ← $ᵗ (U → Wh); let ρ ← $ᵗ R; let s ← sim (hc.base.pk k)}[
            ∃ o ∈ hc.toConstruction.simOut H k s,
              hc.hidBad H tab f_bg k a (some (ρ, o.1, o.2))]) +
      (1 - θ) ^ T * prEvent (pure (Malleable.wins hc.base H k
        (hc.toConstruction.botTree tab a.toFull)) : ProbComp Prop) := by
  set Psim :=
    Pr{let f_bg ← $ᵗ (U → Wh); let ρ ← $ᵗ R; let s ← sim (hc.base.pk k)}[
      Malleable.wins hc.base H k (hc.simTreeVis (hc.base.pk k) tab f_bg ρ s a)] +
    Pr{let f_bg ← $ᵗ (U → Wh); let ρ ← $ᵗ R; let s ← sim (hc.base.pk k)}[
      ∃ o ∈ hc.toConstruction.simOut H k s, hc.hidBad H tab f_bg k a (some (ρ, o.1, o.2))]
  set ι := prEvent (pure (Malleable.wins hc.base H k
    (hc.toConstruction.botTree tab a.toFull)) : ProbComp Prop)
  induction T with
  | zero =>
    rw [pow_zero, one_mul]
    by_cases hE : hc.toConstruction.badH H tab k a.toFull none
    · have hw : Malleable.wins hc.base H k (hc.toConstruction.botTree tab a.toFull) :=
        hc.toConstruction.wins_botTree H k tab a.toFull hE
      have hι : 1 ≤ ι := by simp [ι, hw]
      exact (prEvent_le_one _).trans (hι.trans le_add_self)
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun rs h => hE ?_) zero_le
      simpa [Construction.rounds] using h
  | succ n ih =>
    set θr := Pr{let wf ← $ᵗ (W × (U → Wh))}[(hc.search H k wf.1 wf.2).isSome] with hθr
    set θ' := Pr{let wf ← $ᵗ (W × (U → Wh))}[¬ (hc.search H k wf.1 wf.2).isSome] with hθ'
    have hsum : θr + θ' ≤ 1 := by
      rw [hθr, hθ', prEvent_add_prEvent_not_eq_prEvent_true]
      exact prEvent_le_one _
    have hfail : θ' ≤ 1 - θ := by
      rw [hθ', prEvent_not_eq_one_sub]
      exact tsub_le_tsub_left hθ 1
    let A (x : R × (W × (U → Wh))) : Prop :=
      ∃ g, hc.search H k x.2.1 x.2.2 = some g ∧
        hc.toConstruction.badH H tab k a.toFull (some (x.1, g, x.2))
    let B (x : R × (W × (U → Wh))) : Prop := ¬ (hc.search H k x.2.1 x.2.2).isSome
    let C (rs : Fin n → R × (W × (U → Wh))) : Prop :=
      hc.toConstruction.badH H tab k a.toFull (hc.toConstruction.rounds H k (List.ofFn rs))
    have hA : Pr{let x ← $ᵗ (R × (W × (U → Wh)))}[A x] ≤ Γ * θr * Psim :=
      hc.single_round_hiding_le sim Γ hΓ H k a tab
    have hB : Pr{let x ← $ᵗ (R × (W × (U → Wh)))}[B x] = θ' := by
      rw [SampleableType.prEvent_uniformSample_prod]
      exact OracleComp.prEvent_bind_const ($ᵗ R : ProbComp R)
        ((fun wf => ¬ (hc.search H k wf.1 wf.2).isSome) <$> ($ᵗ (W × (U → Wh))))
    calc
      _ = Pr{let x ← $ᵗ (R × (W × (U → Wh))); let rs ← $ᵗ (Fin n → R × (W × (U → Wh)))}[
            hc.toConstruction.badH H tab k a.toFull
              (hc.toConstruction.rounds H k (List.ofFn (Fin.cons x rs)))] :=
        prEvent_uniformSample_finCons _
      _ ≤ Pr{let x ← $ᵗ (R × (W × (U → Wh))); let rs ← $ᵗ (Fin n → R × (W × (U → Wh)))}[
            A x ∨ (B x ∧ C rs)] := by
        refine prEvent_bind_mono' _ _ _ fun x _ => prEvent_mono _ _ _ fun rs h => ?_
        obtain ⟨ρ, wf⟩ := x
        rw [List.ofFn_cons] at h
        cases hs : hc.search H k wf.1 wf.2 with
        | none =>
          have e : hc.toConstruction.rounds H k ((ρ, wf) :: List.ofFn rs) =
              hc.toConstruction.rounds H k (List.ofFn rs) := by
            simp only [Construction.rounds, toConstruction, hs]
          rw [e] at h
          exact Or.inr ⟨by simp [B, hs], h⟩
        | some g =>
          have e : hc.toConstruction.rounds H k ((ρ, wf) :: List.ofFn rs) = some (ρ, g, wf) := by
            simp only [Construction.rounds, toConstruction, hs]
          rw [e] at h
          exact Or.inl ⟨g, hs, h⟩
      _ ≤ Pr{let x ← $ᵗ (R × (W × (U → Wh))); let rs ← $ᵗ (Fin n → R × (W × (U → Wh)))}[A x] +
          Pr{let x ← $ᵗ (R × (W × (U → Wh))); let rs ← $ᵗ (Fin n → R × (W × (U → Wh)))}[
            B x ∧ C rs] := by
        have h := prEvent_or_le
          (do let x ← $ᵗ (R × (W × (U → Wh)))
              let rs ← $ᵗ (Fin n → R × (W × (U → Wh)))
              pure (x, rs) : ProbComp _)
          (fun z => A z.1) (fun z => B z.1 ∧ C z.2)
        simpa only [prEvent_norm] using h
      _ ≤ Γ * θr * Psim + θ' * (Γ * Psim + (1 - θ) ^ n * ι) := by
        refine add_le_add ((pr_drop_le _ _ A).trans hA) ?_
        rw [prEvent_bind_bind_and, hB]
        gcongr
      _ = (θr + θ') * (Γ * Psim) + θ' * ((1 - θ) ^ n * ι) := by ring
      _ ≤ 1 * (Γ * Psim) + (1 - θ) * ((1 - θ) ^ n * ι) := by gcongr
      _ = Γ * Psim + (1 - θ) ^ (n + 1) * ι := by rw [one_mul, ← mul_assoc, pow_succ']

/-! ## 3. Theorem 2 with nonzero `ε_hid` (finite cap `T ≥ 1` and unbounded `T → ∞`) -/

section MainTheorems
variable [Fintype X] [DecidableEq X] [SampleableType V]
variable [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R]
variable [SampleableType W] [SampleableType (U → Wh)] [SampleableType R]

/-- Finite-cap one-time unforgeability advantage of a `HiddenAdversary`. -/
noncomputable def advantage (T : Nat) (adv : HiddenAdversary X V P M R W U Wh G) : ℝ≥0∞ :=
  hc.toConstruction.advantage T adv.toFull

/-- Unbounded `T → ∞` one-time unforgeability advantage of a `HiddenAdversary`. -/
noncomputable def unboundedAdvantage (adv : HiddenAdversary X V P M R W U Wh G) : ℝ≥0∞ :=
  hc.toConstruction.unboundedAdvantage adv.toFull

/-- **Theorem 2 (`thm:script`) with hidden oracle inputs, cap-independent finite-`T` form:**
    for every `T ≥ 1`,
      `hc.advantage T adv ≤ Γ * (Adv_base(B₁) + hidAdvantage sim adv) + (1 - θ)^T * Adv_base(B₂)
        + (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹) / |R| + (Qc + 1) * α`. -/
theorem unforgeable_hiding_uniform_exact
    (sim : Simulator X V P N S t G (W × (U → Wh))) (α Γ θ : ℝ≥0∞)
    (hα : hc.toConstruction.ForgerBound α) (hΓ : hc.SimulatableVis sim Γ)
    (hθ : ∀ H, ∀ k ∈ support (hc.base.keygen H),
      θ ≤ Pr{let wf ← $ᵗ (W × (U → Wh))}[(hc.search H k wf.1 wf.2).isSome])
    (T Qc : Nat) (hT : 0 < T) (adv : HiddenAdversary X V P M R W U Wh G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc) :
    hc.advantage T adv ≤
      Γ * (Malleable.advantage hc.base (hc.simReductionVis sim adv) + hc.hidAdvantage sim adv) +
      (1 - θ) ^ T * Malleable.advantage hc.base (hc.botReductionVis adv) +
      (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α := by
  obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hT)
  have hreal : hc.advantage (T + 1) adv = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← hc.base.keygen H
      let a ← adv (hc.base.pk k)
      let tab ← $ᵗ (M × R → W × (U → Wh))
      let ρs ← $ᵗ (Fin (T + 1) → R)
      pure (hc.toConstruction.wins H tab k ρs a.toFull)) := by
    simp only [advantage, Construction.advantage, Construction.experiment,
      HiddenAdversary.toFull, prEvent_norm]
    refine prEvent_bind_congr' _ _ _ fun H => ?_
    have h := prEvent_swap ($ᵗ (M × R → W × (U → Wh)))
      (do let k ← hc.base.keygen H; let a ← adv (hc.base.pk k); pure (k, a))
      (fun tab ka => (fun ρs => hc.toConstruction.wins H tab ka.1 ρs ka.2.toFull) <$>
        ($ᵗ (Fin (T + 1) → R)))
    simp only [prEvent_norm] at h ⊢
    exact h
  have hsim : Malleable.advantage hc.base (hc.simReductionVis sim adv) = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← hc.base.keygen H
      let a ← adv (hc.base.pk k)
      let tab ← $ᵗ (M × R → W × (U → Wh))
      let f_bg ← $ᵗ (U → Wh)
      let ρ ← $ᵗ R
      let s ← sim (hc.base.pk k)
      pure (Malleable.wins hc.base H k (hc.simTreeVis (hc.base.pk k) tab f_bg ρ s a))) := by
    simp only [Malleable.advantage, Malleable.experiment, simReductionVis, prEvent_norm]
  have hbot : Malleable.advantage hc.base (hc.botReductionVis adv) = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← hc.base.keygen H
      let a ← adv (hc.base.pk k)
      let tab ← $ᵗ (M × R → W × (U → Wh))
      pure (Malleable.wins hc.base H k (hc.toConstruction.botTree tab a.toFull))) := by
    simp only [Malleable.advantage, Malleable.experiment, botReductionVis,
      Construction.botReduction, HiddenAdversary.toFull, toConstruction, prEvent_norm]
  have hhid : hc.hidAdvantage sim adv = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← hc.base.keygen H
      let a ← adv (hc.base.pk k)
      let tab ← $ᵗ (M × R → W × (U → Wh))
      let f_bg ← $ᵗ (U → Wh)
      let ρ ← $ᵗ R
      let s ← sim (hc.base.pk k)
      pure (∃ o ∈ hc.toConstruction.simOut H k s,
        hc.hidBad H tab f_bg k a (some (ρ, o.1, o.2)))) := by
    simp only [hidAdvantage, prEvent_norm]
  have hcombo_all : ∀ {β : Type} (mx : ProbComp β) (f g₁ g₂ g₃ : β → ProbComp Prop) (Γ δ ε : ℝ≥0∞),
      (∀ b, prEvent (f b) ≤ Γ * (prEvent (g₁ b) + prEvent (g₂ b)) + δ * prEvent (g₃ b) + ε) →
      prEvent (mx >>= f) ≤
        Γ * (prEvent (mx >>= g₁) + prEvent (mx >>= g₂)) + δ * prEvent (mx >>= g₃) + ε := by
    intro β mx f g₁ g₂ g₃ Γ δ ε h
    let : MeasurableSpace β := ⊤
    rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete, prEvent_bind_of_discrete,
      prEvent_bind_of_discrete]
    calc
      _ ≤ ∫⁻ b, (Γ * (prEvent (g₁ b) + prEvent (g₂ b)) + δ * prEvent (g₃ b) + ε) ∂𝒟[mx] :=
        MeasureTheory.lintegral_mono h
      _ = Γ * (∫⁻ b, prEvent (g₁ b) ∂𝒟[mx] + ∫⁻ b, prEvent (g₂ b) ∂𝒟[mx]) +
          δ * ∫⁻ b, prEvent (g₃ b) ∂𝒟[mx] + ε * 𝒟[mx] Set.univ := by
        rw [MeasureTheory.lintegral_add_right _ measurable_const,
          MeasureTheory.lintegral_add_right _ Measurable.of_discrete,
          MeasureTheory.lintegral_const_mul _ Measurable.of_discrete,
          MeasureTheory.lintegral_add_right _ Measurable.of_discrete,
          MeasureTheory.lintegral_const_mul _ Measurable.of_discrete,
          MeasureTheory.lintegral_const]
      _ ≤ _ := by
        gcongr
        exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)
  have hcombo : ∀ {β : Type} (mx : ProbComp β) (f g₁ g₂ g₃ : β → ProbComp Prop) (Γ δ ε : ℝ≥0∞),
      (∀ b ∈ support mx,
        prEvent (f b) ≤ Γ * (prEvent (g₁ b) + prEvent (g₂ b)) + δ * prEvent (g₃ b) + ε) →
      prEvent (mx >>= f) ≤
        Γ * (prEvent (mx >>= g₁) + prEvent (mx >>= g₂)) + δ * prEvent (mx >>= g₃) + ε := by
    intro β mx f g₁ g₂ g₃ Γ δ ε h
    rw [bind_eq_attach_bind mx f, bind_eq_attach_bind mx g₁, bind_eq_attach_bind mx g₂,
      bind_eq_attach_bind mx g₃]
    exact hcombo_all _ _ _ _ _ _ _ _ fun b => h b.1 b.2
  rw [hreal, hsim, hbot, hhid, add_assoc]
  refine hcombo _ _ _ _ _ _ _ _ fun H _ => ?_
  refine hcombo _ _ _ _ _ _ _ _ fun k hk => ?_
  refine hcombo _ _ _ _ _ _ _ _ fun a ha => ?_
  let r (ρs : Fin (T + 1) → R) (ws : Fin (T + 1) → W × (U → Wh)) :=
    hc.toConstruction.rounds H k (List.ofFn fun j => (ρs j, ws j))
  have haFull : a.toFull.Within Qc := HiddenTree.toFull_within (hadv _ a ha)
  have h1 : Pr{let tab ← $ᵗ (M × R → W × (U → Wh)); let ws ← $ᵗ (Fin (T + 1) → W × (U → Wh));
               let ρs ← $ᵗ (Fin (T + 1) → R)}[
      hc.toConstruction.badUpto H tab k a.toFull ρs ws] ≤
      (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R :=
    prEvent_bind_le' _ _ _ fun tab _ =>
      hc.toConstruction.badUpto_uniform_bound H k a.toFull tab T Qc θ (hθ H k hk) haFull
  have h3 : Pr{let tab ← $ᵗ (M × R → W × (U → Wh)); let ρs ← $ᵗ (Fin (T + 1) → R);
               let ws ← $ᵗ (Fin (T + 1) → W × (U → Wh))}[
      hc.toConstruction.varWin H tab k a.toFull (r ρs ws)] ≤ (Qc + 1) * α := by
    rw [pr_rotate ($ᵗ (M × R → W × (U → Wh))) ($ᵗ (Fin (T + 1) → R))
      ($ᵗ (Fin (T + 1) → W × (U → Wh)))
      fun tab ρs ws => hc.toConstruction.varWin H tab k a.toFull (r ρs ws)]
    exact prEvent_bind_le' _ _ _ fun ρs _ => prEvent_bind_le' _ _ _ fun ws _ =>
      hc.toConstruction.step3 α hα H k a.toFull Qc haFull (r ρs ws) fun ρ g w h =>
        hc.toConstruction.rounds_search H k _ ρ g w h
  have h2 : Pr{let tab ← $ᵗ (M × R → W × (U → Wh)); let ρs ← $ᵗ (Fin (T + 1) → R);
               let ws ← $ᵗ (Fin (T + 1) → W × (U → Wh))}[
      hc.toConstruction.badH H tab k a.toFull (r ρs ws)] ≤
      Γ * (Pr{let tab ← $ᵗ (M × R → W × (U → Wh)); let f_bg ← $ᵗ (U → Wh);
              let ρ ← $ᵗ R; let s ← sim (hc.base.pk k)}[
            Malleable.wins hc.base H k (hc.simTreeVis (hc.base.pk k) tab f_bg ρ s a)] +
           Pr{let tab ← $ᵗ (M × R → W × (U → Wh)); let f_bg ← $ᵗ (U → Wh);
              let ρ ← $ᵗ R; let s ← sim (hc.base.pk k)}[
            ∃ o ∈ hc.toConstruction.simOut H k s,
              hc.hidBad H tab f_bg k a (some (ρ, o.1, o.2))]) +
      (1 - θ) ^ (T + 1) * Pr{let tab ← $ᵗ (M × R → W × (U → Wh))}[
        Malleable.wins hc.base H k (hc.toConstruction.botTree tab a.toFull)] := by
    have hb : Function.Bijective (Function.uncurry fun (ρs : Fin (T + 1) → R)
        (ws : Fin (T + 1) → W × (U → Wh)) =>
        (fun j => (ρs j, ws j) : Fin (T + 1) → R × (W × (U → Wh)))) :=
      ⟨fun x y h => Prod.ext (funext fun j => (Prod.mk.inj (congrFun h j)).1)
        (funext fun j => (Prod.mk.inj (congrFun h j)).2),
       fun rs => ⟨(fun j => (rs j).1, fun j => (rs j).2), rfl⟩⟩
    have key := hcombo ($ᵗ (M × R → W × (U → Wh)))
      (fun tab => do
        let ρs ← $ᵗ (Fin (T + 1) → R); let ws ← $ᵗ (Fin (T + 1) → W × (U → Wh))
        pure (hc.toConstruction.badH H tab k a.toFull (r ρs ws)))
      (fun tab => do
        let f_bg ← $ᵗ (U → Wh); let ρ ← $ᵗ R; let s ← sim (hc.base.pk k)
        pure (Malleable.wins hc.base H k (hc.simTreeVis (hc.base.pk k) tab f_bg ρ s a)))
      (fun tab => do
        let f_bg ← $ᵗ (U → Wh); let ρ ← $ᵗ R; let s ← sim (hc.base.pk k)
        pure (∃ o ∈ hc.toConstruction.simOut H k s,
          hc.hidBad H tab f_bg k a (some (ρ, o.1, o.2))))
      (fun tab => pure (Malleable.wins hc.base H k (hc.toConstruction.botTree tab a.toFull)))
      Γ ((1 - θ) ^ (T + 1)) 0
      (fun tab _ => by
        have h := hc.step2_decay_hiding sim Γ θ hΓ H k (hθ H k hk) a tab (T + 1)
        rw [← SampleableType.prEvent_uniformSample_pair_of_bijective hb
          (fun rs => hc.toConstruction.badH H tab k a.toFull
            (hc.toConstruction.rounds H k (List.ofFn rs)))] at h
        simpa only [prEvent_norm, add_zero] using h)
    simpa only [prEvent_norm, add_zero] using key
  have hfixed :
      Pr{let tab ← $ᵗ (M × R → W × (U → Wh)); let ρs ← $ᵗ (Fin (T + 1) → R)}[
        hc.toConstruction.wins H tab k ρs a.toFull] ≤
      Γ * (Pr{let tab ← $ᵗ (M × R → W × (U → Wh)); let f_bg ← $ᵗ (U → Wh);
              let ρ ← $ᵗ R; let s ← sim (hc.base.pk k)}[
            Malleable.wins hc.base H k (hc.simTreeVis (hc.base.pk k) tab f_bg ρ s a)] +
           Pr{let tab ← $ᵗ (M × R → W × (U → Wh)); let f_bg ← $ᵗ (U → Wh);
              let ρ ← $ᵗ R; let s ← sim (hc.base.pk k)}[
            ∃ o ∈ hc.toConstruction.simOut H k s,
              hc.hidBad H tab f_bg k a (some (ρ, o.1, o.2))]) +
      (1 - θ) ^ (T + 1) * Pr{let tab ← $ᵗ (M × R → W × (U → Wh))}[
        Malleable.wins hc.base H k (hc.toConstruction.botTree tab a.toFull)] +
      ((Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) := by
    calc
      _ ≤ Pr{let tab ← $ᵗ (M × R → W × (U → Wh)); let ρs ← $ᵗ (Fin (T + 1) → R);
             let ws ← $ᵗ (Fin (T + 1) → W × (U → Wh))}[
            hc.toConstruction.idealWin H tab k a.toFull (r ρs ws)] +
          Pr{let tab ← $ᵗ (M × R → W × (U → Wh)); let ws ← $ᵗ (Fin (T + 1) → W × (U → Wh));
             let ρs ← $ᵗ (Fin (T + 1) → R)}[
            hc.toConstruction.badUpto H tab k a.toFull ρs ws] :=
        hc.toConstruction.step1_stopped H k a.toFull T
      _ ≤ (Pr{let tab ← $ᵗ (M × R → W × (U → Wh)); let ρs ← $ᵗ (Fin (T + 1) → R);
              let ws ← $ᵗ (Fin (T + 1) → W × (U → Wh))}[
             hc.toConstruction.badH H tab k a.toFull (r ρs ws)] +
           Pr{let tab ← $ᵗ (M × R → W × (U → Wh)); let ρs ← $ᵗ (Fin (T + 1) → R);
              let ws ← $ᵗ (Fin (T + 1) → W × (U → Wh))}[
             hc.toConstruction.varWin H tab k a.toFull (r ρs ws)]) +
          Pr{let tab ← $ᵗ (M × R → W × (U → Wh)); let ws ← $ᵗ (Fin (T + 1) → W × (U → Wh));
             let ρs ← $ᵗ (Fin (T + 1) → R)}[
            hc.toConstruction.badUpto H tab k a.toFull ρs ws] := by
        gcongr
        have h := prEvent_or_le
          (do let tab ← $ᵗ (M × R → W × (U → Wh))
              let ρs ← $ᵗ (Fin (T + 1) → R)
              let ws ← $ᵗ (Fin (T + 1) → W × (U → Wh))
              pure (tab, ρs, ws) : ProbComp _)
          (fun z => hc.toConstruction.badH H z.1 k a.toFull (r z.2.1 z.2.2))
          (fun z => hc.toConstruction.varWin H z.1 k a.toFull (r z.2.1 z.2.2))
        refine le_trans ?_ (by simpa only [prEvent_norm] using h)
        exact prEvent_bind_mono' _ _ _ fun tab _ => prEvent_bind_mono' _ _ _ fun ρs _ =>
          prEvent_mono _ _ _ fun ws hw => hc.toConstruction.idealWin_cover H tab k a.toFull _ hw
      _ ≤ _ := by
        have hsum := add_le_add (add_le_add h2 h3) h1
        calc _ ≤ _ := hsum
          _ = _ := by ring
  simpa only [prEvent_norm] using hfixed

/-- **Theorem 2 (`thm:script`) with explicit nonzero `ε_hid` bound (finite cap `T ≥ 1`):**
    given `hc.hidAdvantage sim adv ≤ ε_hid`,
      `hc.advantage T adv ≤ Γ * (Adv_base(B₁) + ε_hid) + (1 - θ)^T * Adv_base(B₂)
        + (Qc/θ + 1/θ²)/|R| + (Qc + 1)*α`. -/
theorem unforgeable_hiding_uniform
    (sim : Simulator X V P N S t G (W × (U → Wh))) (α Γ θ ε_hid : ℝ≥0∞)
    (hα : hc.toConstruction.ForgerBound α) (hΓ : hc.SimulatableVis sim Γ)
    (hθ : ∀ H, ∀ k ∈ support (hc.base.keygen H),
      θ ≤ Pr{let wf ← $ᵗ (W × (U → Wh))}[(hc.search H k wf.1 wf.2).isSome])
    (T Qc : Nat) (hT : 0 < T) (adv : HiddenAdversary X V P M R W U Wh G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc)
    (hHid : hc.hidAdvantage sim adv ≤ ε_hid) :
    hc.advantage T adv ≤
      Γ * (Malleable.advantage hc.base (hc.simReductionVis sim adv) + ε_hid) +
      (1 - θ) ^ T * Malleable.advantage hc.base (hc.botReductionVis adv) +
      (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α :=
  (hc.unforgeable_hiding_uniform_exact sim α Γ θ hα hΓ hθ T Qc hT adv hadv).trans (by gcongr)

/-- **Theorem 2 (`thm:script`) with nonzero `ε_hid` in the unbounded `T → ∞` limit (no `B₂`):**
    under `0 < θ`, the timeout term vanishes and the exact paper bound holds:
      `hc.unboundedAdvantage adv ≤ Γ * (Adv_base(B₁) + ε_hid) + (Qc/θ + 1/θ²)/|R| + (Qc + 1)*α`. -/
theorem unforgeable_hiding_unbounded
    (sim : Simulator X V P N S t G (W × (U → Wh))) (α Γ θ ε_hid : ℝ≥0∞)
    (hα : hc.toConstruction.ForgerBound α) (hΓ : hc.SimulatableVis sim Γ)
    (hθpos : 0 < θ)
    (hθ : ∀ H, ∀ k ∈ support (hc.base.keygen H),
      θ ≤ Pr{let wf ← $ᵗ (W × (U → Wh))}[(hc.search H k wf.1 wf.2).isSome])
    (Qc : Nat) (adv : HiddenAdversary X V P M R W U Wh G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc)
    (hHid : hc.hidAdvantage sim adv ≤ ε_hid) :
    hc.unboundedAdvantage adv ≤
      Γ * (Malleable.advantage hc.base (hc.simReductionVis sim adv) + ε_hid) +
      (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α := by
  refine iSup_le fun T₀ => ?_
  refine Construction.le_of_forall_add_pow_mul_le
    (C := Malleable.advantage hc.base (hc.botReductionVis adv))
    hθpos (prEvent_le_one _) fun T hT => ?_
  have hle : T₀ ≤ max T₀ T := le_max_left _ _
  have hpos : 0 < max T₀ T := lt_of_lt_of_le hT (le_max_right _ _)
  have hpow : (1 - θ) ^ max T₀ T ≤ (1 - θ) ^ T :=
    pow_le_pow_of_le_one zero_le tsub_le_self (le_max_right _ _)
  calc hc.toConstruction.advantageWithin T₀ adv.toFull
      ≤ hc.toConstruction.advantageWithin (max T₀ T) adv.toFull :=
        hc.toConstruction.advantageWithin_mono adv.toFull hle
    _ ≤ hc.advantage (max T₀ T) adv :=
        hc.toConstruction.advantageWithin_le_advantage (max T₀ T) adv.toFull
    _ ≤ Γ * (Malleable.advantage hc.base (hc.simReductionVis sim adv) + ε_hid) +
        (1 - θ) ^ max T₀ T * Malleable.advantage hc.base (hc.botReductionVis adv) +
        (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α :=
        hc.unforgeable_hiding_uniform sim α Γ θ ε_hid hα hΓ hθ (max T₀ T) Qc hpos adv hadv hHid
    _ ≤ Γ * (Malleable.advantage hc.base (hc.simReductionVis sim adv) + ε_hid) +
        (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α +
        (1 - θ) ^ T * Malleable.advantage hc.base (hc.botReductionVis adv) := by
        have : (1 - θ) ^ max T₀ T * Malleable.advantage hc.base (hc.botReductionVis adv) ≤
            (1 - θ) ^ T * Malleable.advantage hc.base (hc.botReductionVis adv) := by gcongr
        calc _ = (Γ * (Malleable.advantage hc.base (hc.simReductionVis sim adv) + ε_hid) +
                  (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) +
                 (1 - θ) ^ max T₀ T * Malleable.advantage hc.base (hc.botReductionVis adv) := by ring
          _ ≤ _ := add_le_add le_rfl this

/-- Query-budgeted finite-cap Theorem 2 with nonzero `ε_hid`. -/
theorem retry_compose_hiding_budgeted
    (sim : Simulator X V P N S t G (W × (U → Wh))) (α Γ θ ε_hid ε_sim ε_bot : ℝ≥0∞)
    (hα : hc.toConstruction.ForgerBound α) (hΓ : hc.SimulatableVis sim Γ)
    (hθ : ∀ H, ∀ k ∈ support (hc.base.keygen H),
      θ ≤ Pr{let wf ← $ᵗ (W × (U → Wh))}[(hc.search H k wf.1 wf.2).isSome])
    (T Qc Qh Qs : Nat) (hT : 0 < T) (adv : HiddenAdversary X V P M R W U Wh G)
    (hQc : ∀ p, ∀ a ∈ support (adv p), a.Within Qc)
    (hQh : ∀ p, ∀ a ∈ support (adv p), a.HashWithin Qh)
    (hQs : ∀ p, ∀ s ∈ support (sim p), s.Within Qs)
    (hHid : hc.hidAdvantage sim adv ≤ ε_hid)
    (hBaseSim : ∀ B : Malleable.Adversary X V P N S t,
      (∀ p, ∀ b ∈ support (B p), b.Within (Qh + Qs)) → Malleable.advantage hc.base B ≤ ε_sim)
    (hBaseBot : ∀ B : Malleable.Adversary X V P N S t,
      (∀ p, ∀ b ∈ support (B p), b.Within Qh) → Malleable.advantage hc.base B ≤ ε_bot) :
    hc.advantage T adv ≤
      Γ * (ε_sim + ε_hid) + (1 - θ) ^ T * ε_bot +
      (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α := by
  have h1 := hc.unforgeable_hiding_uniform sim α Γ θ ε_hid hα hΓ hθ T Qc hT adv hQc hHid
  have hB1 : Malleable.advantage hc.base (hc.simReductionVis sim adv) ≤ ε_sim :=
    hBaseSim _ (hc.simReductionVis_within sim adv Qh Qs hQh hQs)
  have hB2 : Malleable.advantage hc.base (hc.botReductionVis adv) ≤ ε_bot :=
    hBaseBot _ (hc.botReductionVis_within adv Qh hQh)
  exact h1.trans (by gcongr)

/-- Query-budgeted unbounded `T → ∞` Theorem 2 with nonzero `ε_hid` (no `B₂` term). -/
theorem retry_compose_hiding_unbounded_budgeted
    (sim : Simulator X V P N S t G (W × (U → Wh))) (α Γ θ ε_hid ε_sim : ℝ≥0∞)
    (hα : hc.toConstruction.ForgerBound α) (hΓ : hc.SimulatableVis sim Γ)
    (hθpos : 0 < θ)
    (hθ : ∀ H, ∀ k ∈ support (hc.base.keygen H),
      θ ≤ Pr{let wf ← $ᵗ (W × (U → Wh))}[(hc.search H k wf.1 wf.2).isSome])
    (Qc Qh Qs : Nat) (adv : HiddenAdversary X V P M R W U Wh G)
    (hQc : ∀ p, ∀ a ∈ support (adv p), a.Within Qc)
    (hQh : ∀ p, ∀ a ∈ support (adv p), a.HashWithin Qh)
    (hQs : ∀ p, ∀ s ∈ support (sim p), s.Within Qs)
    (hHid : hc.hidAdvantage sim adv ≤ ε_hid)
    (hBaseSim : ∀ B : Malleable.Adversary X V P N S t,
      (∀ p, ∀ b ∈ support (B p), b.Within (Qh + Qs)) → Malleable.advantage hc.base B ≤ ε_sim) :
    hc.unboundedAdvantage adv ≤
      Γ * (ε_sim + ε_hid) +
      (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α := by
  have h1 := hc.unforgeable_hiding_unbounded sim α Γ θ ε_hid hα hΓ hθpos hθ Qc adv hQc hHid
  have hB1 : Malleable.advantage hc.base (hc.simReductionVis sim adv) ≤ ε_sim :=
    hBaseSim _ (hc.simReductionVis_within sim adv Qh Qs hQh hQs)
  exact h1.trans (by gcongr)

end MainTheorems

/-! ## 4. Embedding ordinary `Construction` (`ε_hid = 0`) and nontrivial `ε_hid ∈ (0, 1)` witness -/

/-- Any ordinary `Script.Construction` (with no hidden oracle inputs) embeds into
    `HiddenConstruction` with `U = Empty`, `Wh = PUnit`, `used = ∅`, `vis = ∅`, and
    `hidAdvantage = 0`. -/
def ofConstruction (c : Construction X V K P N S t W G) :
    HiddenConstruction X V K P N S t W Empty PUnit G where
  base := c.base
  search H k w _ := c.search H k w
  used _ _ _ := ∅
  search_congr _ _ _ _ _ _ := rfl
  baseOf := c.baseOf
  vis _ _ _ := ∅
  check p w _ g := c.check p w g
  check_vis _ _ _ _ _ _ := rfl
  search_sign H k w _ g h := c.search_sign H k w g h

theorem ofConstruction_hidAdvantage_eq_zero [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R]
    [SampleableType W] [SampleableType R]
    (c : Construction X V K P N S t W G)
    (sim : Simulator X V P N S t G (W × (Empty → PUnit)))
    (adv : HiddenAdversary X V P M R W Empty PUnit G) :
    (ofConstruction c).hidAdvantage sim adv = 0 := by
  unfold hidAdvantage
  refine le_antisymm ?_ zero_le
  refine prEvent_bind_le' _ _ 0 fun H _ =>
    prEvent_bind_le' _ _ 0 fun k _ =>
    prEvent_bind_le' _ _ 0 fun a _ =>
    prEvent_bind_le' _ _ 0 fun tab _ =>
    prEvent_bind_le' _ _ 0 fun f_bg _ =>
    prEvent_bind_le' _ _ 0 fun ρ _ =>
    le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun s ⟨o, _, hhb⟩ => ?_)
  unfold hidBad at hhb
  cases ha : a.run H tab with
  | output _ _ _ => simp [ha] at hhb
  | request m next =>
    simp only [ha] at hhb
    obtain ⟨u, _, _, _⟩ := hhb
    exact Empty.elim u

end HiddenConstruction

/-! ## 5. Concrete non-vacuous `0 < ε_hid < 1` sanity fixture (`HiddenToy`)

    A minimal PQB-style hidden-oracle construction (`U = Fin 2`) where:
    - the secret key is a uniformly drawn hidden index `k : Fin 2` (`pk k = ()`),
    - `search` inspects only `w` and the secret-dependent coordinate `f k` (`used _ k _ = {k}`),
      succeeding with probability `θ = 1/4` when `w && f k = true`,
    - `vis () _ _ = ∅` (so `k` is a secret hidden input, while `1 - k` is unused),
    - `base.verify` accepts honest signatures (`honest_verifies`) and `ForgerBound (1/2)` holds
      non-vacuously (not via `verify = false`),
    - a `Qc = 1` adversary guessing `u = 0` triggers `Bad_hid` iff `k = 0`, achieving exact
      `ε_hid = 1/2 ∈ (0, 1)` (demonstrating secret-dependent guessing of hidden inputs rather
      than trivial `ε_hid = 1` on any public query!). -/
namespace HiddenToy

/-- Minimal non-vacuous `HiddenConstruction` with secret-dependent `used _ k _ = {k}`,
    `vis = ∅`, honest completeness (`base.verify = true` on honest outputs), and `θ = 1/4`. -/
def construction :
    HiddenConstruction Unit Unit (Fin 2) Unit Unit Bool 1 Bool (Fin 2) Bool Unit where
  base := {
    keygen := fun _ => $ᵗ Fin 2
    pk := fun _ => ()
    allowed := fun _ _ _ => true
    sign := fun _ _ _ _ => true
    verify := fun _ _ _ s => s 0
    mall := fun _ _ τ => if (τ 0).isSome then Set.univ else ∅
    mall_empty := fun _ _ => rfl
    mall_mono := fun _ _ τ₁ τ₂ hle => by
      by_cases h1 : (τ₁ 0).isSome
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h1
        have h2 : (τ₂ 0).isSome := by rw [hle 0 v hv]; simp
        simp [h1, h2]
      · simp [h1]
    mall_self := fun _ _ _ _ => by simp
  }
  search _ k w f := if w && f k then some () else none
  used _ k _ := {k}
  search_congr _ k w f₁ f₂ hf := by
    have hk : f₁ k = f₂ k := hf k (Set.mem_singleton k)
    simp [hk]
  baseOf _ := (fun _ => (), fun _ => true)
  vis _ _ _ := ∅
  check _ w _ _ := w
  check_vis _ _ _ _ _ _ := rfl
  search_sign _ _ _ _ _ _ := rfl

/-- Completeness: every payload produced by `construction.search` passes both `base.verify`
    and `check` (non-vacuous verification). -/
theorem honest_verifies (H : Unit → Unit) (k : Fin 2) (w : Bool) (f : Fin 2 → Bool) (g : Unit)
    (h : construction.search H k w f = some g) :
    construction.base.verify H (construction.base.pk k)
      (construction.baseOf g).1 (construction.baseOf g).2 = true ∧
    construction.check (construction.base.pk k) w f g = true := by
  unfold construction at h ⊢
  dsimp only at h ⊢
  split_ifs at h with hwf
  simp only [Bool.and_eq_true] at hwf
  exact ⟨rfl, hwf.1⟩

/-- Visible-outcome simulator: requests the base component and outputs `g = ()`, `w = true`,
    and uniform `f`. -/
noncomputable def sim :
    Simulator Unit Unit Unit Unit Bool 1 Unit (Bool × (Fin 2 → Bool)) :=
  fun _ => do
    let f ← $ᵗ (Fin 2 → Bool)
    return .request 0 () fun _ => .done ((), (true, f))

private theorem fin2_bool_bijective :
    Function.Bijective (Function.uncurry fun (b0 b1 : Bool) =>
      (fun i : Fin 2 => if i = 0 then b0 else b1)) := by
  refine ⟨fun x y h => ?_, fun f => ⟨(f 0, f 1), funext fun i => by fin_cases i <;> rfl⟩⟩
  cases x with | mk x0 x1 =>
  cases y with | mk y0 y1 =>
  refine Prod.ext ?_ ?_
  · have h0 := congrFun h 0; simpa [Function.uncurry] using h0
  · have h1 := congrFun h 1; simpa [Function.uncurry] using h1

private theorem prEvent_bool_true : Pr{let b ← $ᵗ Bool}[b = true] = (2 : ℝ≥0∞)⁻¹ := by
  have h := SampleableType.prEvent_uniformSample_eq_singleton true
  simpa [Fintype.card_bool] using h

private theorem prEvent_fin2_eval (k : Fin 2) :
    Pr{let f ← $ᵗ (Fin 2 → Bool)}[f k = true] = (2 : ℝ≥0∞)⁻¹ := by
  rw [← SampleableType.prEvent_uniformSample_pair_of_bijective fin2_bool_bijective
    (fun f => f k = true)]
  fin_cases k
  · have hstep : Pr{let x ← $ᵗ Bool; let y ← $ᵗ Bool}[
        (fun i : Fin 2 => if i = 0 then x else y) ((fun i => i) ⟨0, by omega⟩) = true] =
        Pr{let b0 ← $ᵗ Bool; let _ ← $ᵗ Bool}[b0 = true] :=
      prEvent_bind_congr' _ _ _ fun _ => prEvent_congr _ _ _ fun _ => by simp
    rw [hstep, ← SampleableType.prEvent_uniformSample_prod (fun z : Bool × Bool => z.1 = true),
      SampleableType.prEvent_uniformSample_fst (α := Bool) (β := Bool) (fun b0 => b0 = true),
      prEvent_bool_true]
  · have hstep : Pr{let x ← $ᵗ Bool; let y ← $ᵗ Bool}[
        (fun i : Fin 2 => if i = 0 then x else y) ((fun i => i) ⟨1, by omega⟩) = true] =
        Pr{let _ ← $ᵗ Bool; let b1 ← $ᵗ Bool}[b1 = true] :=
      prEvent_bind_congr' _ _ _ fun _ => prEvent_congr _ _ _ fun _ => by simp
    rw [hstep, OracleComp.prEvent_bind_const, prEvent_bool_true]

theorem roundSuccess_eq (H : Unit → Unit) (k : Fin 2) :
    Pr{let wf ← $ᵗ (Bool × (Fin 2 → Bool))}[(construction.search H k wf.1 wf.2).isSome] =
      (1 : ℝ≥0∞) / 4 := by
  rw [SampleableType.prEvent_uniformSample_prod]
  have hrew : Pr{let w ← $ᵗ Bool; let f ← $ᵗ (Fin 2 → Bool)}[
        (construction.search H k w f).isSome] =
      Pr{let w ← $ᵗ Bool; let f ← $ᵗ (Fin 2 → Bool)}[w = true ∧ f k = true] := by
    refine prEvent_bind_congr' _ _ _ fun w => prEvent_congr _ _ _ fun f => ?_
    cases w <;> cases hk : f k <;> simp [construction, hk]
  rw [hrew, prEvent_bind_bind_and, prEvent_bool_true, prEvent_fin2_eval k,
    ENNReal.div_eq_inv_mul, mul_one,
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

theorem simulatableVis : construction.SimulatableVis sim 1 := by
  refine ⟨fun H k s hs => ?_, fun H k E hvis => ?_⟩
  · simp only [sim, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hs
    obtain ⟨f, _, rfl⟩ := hs
    refine ⟨(), (true, f), ?_⟩
    simp only [SimTree.run, construction, Requests.empty, Option.isNone_none,
      Bool.true_and, HiddenConstruction.toConstruction, ↓reduceIte]
    congr 2
    funext i
    fin_cases i
    rfl
  · rw [one_mul, roundSuccess_eq H k, SampleableType.prEvent_uniformSample_prod]
    have hsim : Pr{let s ← sim (construction.base.pk k)}[
        ∃ o ∈ construction.toConstruction.simOut H k s, o ∈ E] =
        Pr{let f ← $ᵗ (Fin 2 → Bool)}[((), (true, f)) ∈ E] := by
      simp only [sim, prEvent_norm]
      refine prEvent_congr _ _ _ fun f => ?_
      simp [Construction.simOut, SimTree.run, construction, Requests.empty,
        HiddenConstruction.toConstruction]
    rw [hsim]
    -- Since `vis = ∅`, `((), (true, f)) ∈ E` is independent of `f`:
    let f0 : Fin 2 → Bool := fun _ => false
    have hinv : ∀ f : Fin 2 → Bool, ((), (true, f)) ∈ E ↔ ((), (true, f0)) ∈ E := fun f =>
      hvis () true f f0 fun u hu => by simp [construction] at hu
    have hrew : Pr{let w ← $ᵗ Bool; let f ← $ᵗ (Fin 2 → Bool)}[
          ∃ g, construction.search H k w f = some g ∧ (g, (w, f)) ∈ E] =
        Pr{let w ← $ᵗ Bool; let f ← $ᵗ (Fin 2 → Bool)}[
          w = true ∧ (f k = true ∧ ((), (true, f0)) ∈ E)] := by
      refine prEvent_bind_congr' _ _ _ fun w => prEvent_congr _ _ _ fun f => ?_
      cases w with
      | false => simp [construction]
      | true =>
        cases hk : f k with
        | false => simp [construction, hk]
        | true =>
          simp only [construction, Bool.true_and, hk, ↓reduceIte, true_and]
          rw [← hinv f]
          constructor
          · rintro ⟨⟨⟩, hE⟩; exact hE
          · intro hE; exact ⟨(), hE⟩
    rw [hrew, prEvent_bind_bind_and, prEvent_bool_true]
    have hsimConst : Pr{let f ← $ᵗ (Fin 2 → Bool)}[((), (true, f)) ∈ E] =
        prEvent (pure (((), (true, f0)) ∈ E) : ProbComp Prop) := by
      rw [prEvent_congr _ _ _ hinv]
      by_cases hE : ((), (true, f0)) ∈ E
      · simp [hE]
      · simp [hE]
    rw [hsimConst]
    by_cases hE : ((), (true, f0)) ∈ E
    · simp only [hE, and_true, prEvent_pure_prop, ↓reduceIte, mul_one, prEvent_fin2_eval k]
      rw [ENNReal.div_eq_inv_mul, mul_one,
        ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    · simp [hE]

/-- Non-vacuous `ForgerBound (1/2)`: since `check` requires `w = true`, a uniform challenge
    accepts with probability `1/2`. -/
theorem forgerBound : construction.toConstruction.ForgerBound ((2 : ℝ≥0∞)⁻¹) := by
  intro H k g₀ _
  rw [SampleableType.prEvent_uniformSample_prod]
  refine le_trans ?_ (le_of_eq prEvent_bool_true)
  have h1 : Pr{let w ← $ᵗ Bool; let f ← $ᵗ (Fin 2 → Bool)}[
        ∃ g, construction.toConstruction.check (construction.toConstruction.base.pk k) (w, f) g = true ∧
          construction.toConstruction.base.verify H (construction.toConstruction.base.pk k)
            (construction.toConstruction.baseOf g).1 (construction.toConstruction.baseOf g).2 = true ∧
          construction.toConstruction.baseOf g ∈
            construction.toConstruction.base.mall H (construction.toConstruction.base.pk k)
              (construction.toConstruction.full g₀)] ≤
      Pr{let w ← $ᵗ Bool; let _ ← $ᵗ (Fin 2 → Bool)}[w = true] :=
    prEvent_bind_mono' _ _ _ fun w _ => prEvent_mono _ _ _ fun f ⟨_, hchk, _, _⟩ => by
      simpa [HiddenConstruction.toConstruction, construction] using hchk
  refine h1.trans (le_of_eq ?_)
  rw [← SampleableType.prEvent_uniformSample_prod (fun z : Bool × (Fin 2 → Bool) => z.1 = true)]
  exact SampleableType.prEvent_uniformSample_fst (α := Bool) (β := Fin 2 → Bool) (fun w => w = true)

/-- Concrete `Qc = 1` adversary that requests a signature on `m = false` and guesses the
    hidden index `u = 0` at the signing label `(false, ρ)`. -/
def probingAdversary : HiddenAdversary Unit Unit Unit Bool Bool Bool (Fin 2) Bool Unit :=
  fun _ => pure (.done (.request false fun
    | none => .done (true, false, ())
    | some (ρ, _) => .hid (false, ρ) 0 fun _ => .done (true, false, ())))

private theorem prEvent_eq_one_of_forall {α : Type} (mx : ProbComp α) (P : α → Prop)
    (h : ∀ x, P x) : Pr{let x ← mx}[P x] = 1 := by
  have heq : Pr{let x ← mx}[P x] = Pr{let _ ← mx}[True] :=
    prEvent_congr mx _ _ fun x => iff_true_intro (h x)
  rw [heq, prEvent_true_eq_one]

private theorem prEvent_bind_eq_one {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop)
    (hf : ∀ a, prEvent (f a) = 1) : prEvent (mx >>= f) = 1 := by
  have h : prEvent (mx >>= f) = prEvent (mx >>= fun _ => pure True) :=
    prEvent_bind_congr' mx f (fun _ => pure True) fun a => by rw [hf a, prEvent_pure_prop]; simp
  rw [h]
  simpa only [← bind_pure_comp] using prEvent_true_eq_one mx

private theorem prEvent_bind_eq_zero {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop)
    (hf : ∀ a, prEvent (f a) = 0) : prEvent (mx >>= f) = 0 :=
  le_antisymm (prEvent_bind_le' mx f 0 fun a _ => le_of_eq (hf a)) zero_le

/-- The `Qc = 1` probing adversary has exact `hidAdvantage = 1/2 ∈ (0, 1)`: it triggers `Bad_hid`
    iff its guess `u = 0` matches the hidden secret `k : Fin 2`! -/
theorem probingAdversary_hidAdvantage :
    construction.hidAdvantage sim probingAdversary = (2 : ℝ≥0∞)⁻¹ := by
  unfold HiddenConstruction.hidAdvantage
  refine (prEvent_bind_congr' _ _ (fun _ => ($ᵗ Fin 2) >>= fun k => pure (k = 0)) fun H => ?_).trans ?_
  · change prEvent (($ᵗ Fin 2) >>= fun k => _) = _
    refine prEvent_bind_congr' _ _ _ fun k => ?_
    simp only [probingAdversary, pure_bind]
    by_cases hk : k = 0
    · subst hk
      rw [prEvent_pure_prop, if_pos rfl]
      refine prEvent_bind_eq_one _ _ fun tab =>
        prEvent_bind_eq_one _ _ fun f_bg =>
        prEvent_bind_eq_one _ _ fun ρ => ?_
      simp only [sim, prEvent_norm]
      refine prEvent_eq_one_of_forall _ _ fun f => ⟨((), (true, f)), ?_, ?_⟩
      · simp [Construction.simOut, SimTree.run, construction, Requests.empty,
          HiddenConstruction.toConstruction]
      · unfold HiddenConstruction.hidBad
        simp [HiddenStrategy.run, HiddenStrategy.hidQueries, construction]
    · rw [prEvent_pure_prop, if_neg hk]
      refine prEvent_bind_eq_zero _ _ fun tab =>
        prEvent_bind_eq_zero _ _ fun f_bg =>
        prEvent_bind_eq_zero _ _ fun ρ => ?_
      simp only [sim, prEvent_norm]
      refine prEvent_eq_zero_of_forall_not _ _ fun f ⟨o, _, hhb⟩ => ?_
      unfold HiddenConstruction.hidBad at hhb
      simp only [HiddenStrategy.run, HiddenStrategy.hidQueries, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq, construction, Set.mem_singleton_iff,
        Set.notMem_empty, not_false_eq_true, and_true] at hhb
      obtain ⟨u, ⟨-, rfl⟩, hu⟩ := hhb
      exact hk hu.symm
  · rw [OracleComp.prEvent_bind_const]
    have heq : prEvent (($ᵗ Fin 2) >>= fun k => pure (k = 0)) = Pr{let k ← $ᵗ Fin 2}[k = 0] := rfl
    rw [heq, SampleableType.prEvent_uniformSample_eq_singleton]
    simp

theorem unforgeable_hiding_unbounded_fixture :
    construction.unboundedAdvantage probingAdversary ≤
      1 * (Malleable.advantage construction.base
            (construction.simReductionVis sim probingAdversary) + (2 : ℝ≥0∞)⁻¹) +
      ((1 : Nat) * ((1 : ℝ≥0∞) / 4)⁻¹ + ((1 : ℝ≥0∞) / 4)⁻¹ * ((1 : ℝ≥0∞) / 4)⁻¹) /
        Fintype.card Bool + ((1 : Nat) + 1) * (2 : ℝ≥0∞)⁻¹ := by
  refine construction.unforgeable_hiding_unbounded sim (2 : ℝ≥0∞)⁻¹ 1 (1 / 4) (2 : ℝ≥0∞)⁻¹
    forgerBound simulatableVis
    (by norm_num) (fun H k _ => le_of_eq (roundSuccess_eq H k).symm) 1 probingAdversary ?_
    (le_of_eq probingAdversary_hidAdvantage)
  intro _ a ha
  simp only [probingAdversary, support_pure, Set.mem_singleton_iff] at ha
  subst ha
  refine .done _ 1 fun r => ?_
  cases r with
  | none => exact .done _ 1 trivial
  | some rg => exact .hid _ _ _ 0 fun _ => .done _ 0 trivial

end HiddenToy
end Introspection.Script
