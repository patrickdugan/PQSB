/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Concrete secp256k1 elliptic-curve model discharging the `CurveData` and `[Fact secpQ.Prime]`
hypotheses across `PQSB`:
1. Defines the affine Weierstrass curve `secpW : y² = x³ + 7` over `ZMod secpP`, proves
   `secpW.IsElliptic` (`Δ ≠ 0`), and uses Mathlib's `AddCommGroup secpW.Point`.
2. Constructs the standard secp256k1 generator `secpG` and half-generator `secpR_pt`
   (`x(secpR_pt) = secpR`), proves `2 • secpR_pt = secpG` and `secpQ • secpG = 0` via a
   zero-subtraction affine slope-witness certificate checked by the Lean kernel (`decide +kernel`,
   zero `native_decide`, zero custom axioms), and proves `secpW.Point` is 2-torsion-free via
   the cubic non-residuacity of `-7 mod secpP`.
3. Constructs the prime-order cyclic subgroup `Secp256k1Subgroup := AddSubgroup.zmultiples secpG`,
   equips it with `Module (ZMod secpQ) Secp256k1Subgroup`, and builds an explicit
   `secp256k1CurveData : CurveData secpQ Secp256k1Subgroup` proving:
   - `secp256k1CurveData.r.val = secpR`,
   - `secp256k1CurveData.c = secpP - secpQ`,
   - exact `≤ 4` / `≤ 2` x-coordinate fiber bound via `WeierstrassCurve.Affine.Point.X_eq_iff`.
4. Instantiates unconditional secp256k1 theorems (`lemma1_secp_unconditional`,
   `segwit_nopins_secp_unconditional`, `legacy_search_bound_secp_unconditional`,
   `tagged_secp_unconditional`, `tag113_forgery_{64,72,80,88,95,96}_unconditional`) with no
   `CurveData` or `[Fact secpQ.Prime]` parameters.

Scope note: `Secp256k1Subgroup := AddSubgroup.zmultiples secpG` is the cyclic subgroup `⟨G⟩` of
exact prime order `secpQ` on `y² = x³ + 7` over `𝔽_secpP`, which discharges every `CurveData`
axiom assumed by `ECDSA.lean` / `Lemma1.lean`. Cofactor 1 (`⟨G⟩ = secpW.Point`, which follows
mathematically from Hasse's bound `|secpP + 1 - #secpW.Point| ≤ 2√secpP` and `secpQ ∣ #secpW.Point`)
is not proved in Lean here.
-/
module

public import PQSB.Secp256k1Prime
public import PQSB.Secp256k1Cert
public import PQSB.Legacy
public import PQSB.MultiPins113
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

@[expose] public section

namespace PQSB

open Finset

/-! ### The secp256k1 Weierstrass curve `y² = x³ + 7` over `ZMod secpP` -/

/-- The affine Weierstrass curve `y² = x³ + 7` over `𝔽_{secpP}`. -/
def secpW : WeierstrassCurve.Affine (ZMod secpP) where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 0
  a₆ := 7

theorem secpW_Δ : secpW.Δ = (-21168 : ZMod secpP) := by
  simp [secpW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem secpW_Δ_ne_zero : secpW.Δ ≠ 0 := by
  rw [secpW_Δ, neg_ne_zero]
  intro h
  have hcast : ((21168 : ℕ) : ZMod secpP) = 0 := by simpa using h
  have hdvd : secpP ∣ 21168 := (ZMod.natCast_eq_zero_iff 21168 secpP).mp hcast
  have hnot : ¬ (secpP ∣ 21168) := by decide +kernel
  exact hnot hdvd

instance instIsEllipticSecpW : secpW.IsElliptic :=
  ⟨Units.isUnit (Units.mk0 secpW.Δ secpW_Δ_ne_zero)⟩

theorem secpW_equation_iff (x y : ZMod secpP) :
    secpW.Equation x y ↔ y ^ 2 = x ^ 3 + 7 := by
  simp [secpW, WeierstrassCurve.Affine.equation_iff]

theorem secpW_negY (x y : ZMod secpP) : secpW.negY x y = -y := by
  simp [secpW, WeierstrassCurve.Affine.negY]

theorem secpP_two_ne_zero : (2 : ZMod secpP) ≠ 0 := by
  intro h
  have hcast : ((2 : ℕ) : ZMod secpP) = 0 := by simpa using h
  have hdvd : secpP ∣ 2 := (ZMod.natCast_eq_zero_iff 2 secpP).mp hcast
  have hnot : ¬ (secpP ∣ 2) := by decide +kernel
  exact hnot hdvd

/-! ### Standard generator `G` and half-generator `R = 2⁻¹ · G` -/

/-- Standard secp256k1 generator `G` x-coordinate. -/
def secpGx : ℕ := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798

/-- Standard secp256k1 generator `G` y-coordinate. -/
def secpGy : ℕ := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

/-- y-coordinate of the half-generator `R = (secpR, secpRy)` satisfying `2 • R = G`. -/
def secpRy : ℕ := 0xc0c686408d517dfd67c2367651380d00d126e4229631fd03f8ff35eef1a61e3c

private theorem nat_eq_zmod_of_mod_eq {a b : ℕ} (h : a % secpP = b % secpP) :
    (a : ZMod secpP) = (b : ZMod secpP) :=
  (ZMod.natCast_eq_natCast_iff' a b secpP).mpr h

private theorem zmod_ne_zero_of_mod_ne_zero {a : ℕ} (h : a % secpP ≠ 0) :
    (a : ZMod secpP) ≠ 0 := by
  intro hz
  have hdvd : secpP ∣ a := (ZMod.natCast_eq_zero_iff a secpP).mp hz
  exact h (Nat.mod_eq_zero_of_dvd hdvd)

private theorem zmod_ne_of_mod_ne {a b : ℕ} (h : a % secpP ≠ b % secpP) :
    (a : ZMod secpP) ≠ (b : ZMod secpP) := by
  intro heq
  exact h ((ZMod.natCast_eq_natCast_iff' a b secpP).mp heq)

theorem secpG_eq : secpW.Equation (secpGx : ZMod secpP) (secpGy : ZMod secpP) := by
  rw [secpW_equation_iff]
  have h : (secpGy * secpGy) % secpP = (secpGx * secpGx * secpGx + 7) % secpP := by
    decide +kernel
  have hz := nat_eq_zmod_of_mod_eq h
  push_cast at hz
  linear_combination hz

theorem secpR_eq : secpW.Equation (secpR : ZMod secpP) (secpRy : ZMod secpP) := by
  rw [secpW_equation_iff]
  have h : (secpRy * secpRy) % secpP = (secpR * secpR * secpR + 7) % secpP := by
    decide +kernel
  have hz := nat_eq_zmod_of_mod_eq h
  push_cast at hz
  linear_combination hz

/-- The standard generator `G` as a point on `secpW`. -/
def secpG : secpW.Point := WeierstrassCurve.Affine.Point.mk secpG_eq

/-- The half-generator `R = (secpR, secpRy)` as a point on `secpW`. -/
def secpR_pt : secpW.Point := WeierstrassCurve.Affine.Point.mk secpR_eq

theorem secpG_ne_zero : secpG ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

/-! ### Zero-subtraction affine slope-witness checker for kernel scalar multiplication -/

/-- Decidable check that `2 • (x, y) = (x', y')` on `secpW` with affine tangent slope `lam`. -/
def dblStepValid (x y x' y' lam : ℕ) : Bool :=
  decide (y % secpP ≠ 0) &&
  decide ((2 * y * lam) % secpP = (3 * x * x) % secpP) &&
  decide ((lam * lam) % secpP = (x' + 2 * x) % secpP) &&
  decide ((y' + y + lam * x') % secpP = (lam * x) % secpP)

/-- Decidable check that `(x1, y1) + (x2, y2) = (x3, y3)` on `secpW` with secant slope `lam`. -/
def addStepValid (x1 y1 x2 y2 x3 y3 lam : ℕ) : Bool :=
  decide (x1 % secpP ≠ x2 % secpP) &&
  decide ((x2 * lam + y1) % secpP = (x1 * lam + y2) % secpP) &&
  decide ((lam * lam) % secpP = (x3 + x1 + x2) % secpP) &&
  decide ((y3 + y1 + lam * x3) % secpP = (lam * x1) % secpP)

/-- Decidable verification of a double-and-add witness chain for `endN • G = (endX, endY)`. -/
def checkChain (curX curY curN : ℕ) : List (Bool × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], endX, endY, endN =>
      decide (curX % secpP = endX % secpP) &&
      decide (curY % secpP = endY % secpP) &&
      decide (curN = endN)
  | (false, nx, ny, lam) :: rest, endX, endY, endN =>
      dblStepValid curX curY nx ny lam &&
      checkChain nx ny (2 * curN) rest endX endY endN
  | (true, nx, ny, lam) :: rest, endX, endY, endN =>
      addStepValid curX curY secpGx secpGy nx ny lam &&
      checkChain nx ny (curN + 1) rest endX endY endN

private theorem dblStep_sound {x y x' y' lam : ℕ}
    (heq : secpW.Equation (x : ZMod secpP) (y : ZMod secpP))
    (hv : dblStepValid x y x' y' lam = true) :
    ∃ heq' : secpW.Equation (x' : ZMod secpP) (y' : ZMod secpP),
      WeierstrassCurve.Affine.Point.mk heq + WeierstrassCurve.Affine.Point.mk heq =
        WeierstrassCurve.Affine.Point.mk heq' := by
  simp only [dblStepValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨hy0m, h1m⟩, h2m⟩, h3m⟩
  have hy0 : (y : ZMod secpP) ≠ 0 := zmod_ne_zero_of_mod_ne_zero hy0m
  have h2y : (2 : ZMod secpP) * (y : ZMod secpP) ≠ 0 := mul_ne_zero secpP_two_ne_zero hy0
  have hy_ne : (y : ZMod secpP) ≠ secpW.negY (x : ZMod secpP) (y : ZMod secpP) := by
    rw [secpW_negY]
    intro heq_y
    have hzero : (2 : ZMod secpP) * (y : ZMod secpP) = 0 := by linear_combination heq_y
    exact h2y hzero
  have hz1 : (2 : ZMod secpP) * (y : ZMod secpP) * (lam : ZMod secpP) =
      3 * (x : ZMod secpP) * (x : ZMod secpP) := by
    have := nat_eq_zmod_of_mod_eq h1m; push_cast at this; linear_combination this
  have hz2 : (lam : ZMod secpP) * (lam : ZMod secpP) =
      (x' : ZMod secpP) + 2 * (x : ZMod secpP) := by
    have := nat_eq_zmod_of_mod_eq h2m; push_cast at this; linear_combination this
  have hz3 : (y' : ZMod secpP) + (y : ZMod secpP) + (lam : ZMod secpP) * (x' : ZMod secpP) =
      (lam : ZMod secpP) * (x : ZMod secpP) := by
    have := nat_eq_zmod_of_mod_eq h3m; push_cast at this; linear_combination this
  have hslope : secpW.slope (x : ZMod secpP) (x : ZMod secpP) (y : ZMod secpP) (y : ZMod secpP) =
      (lam : ZMod secpP) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
    simp only [secpW, WeierstrassCurve.Affine.negY]
    have hden : (y : ZMod secpP) - (-(y : ZMod secpP) - 0 * (x : ZMod secpP) - 0) =
        2 * (y : ZMod secpP) := by ring
    rw [hden, div_eq_iff h2y]
    linear_combination -hz1
  have hx' : secpW.addX (x : ZMod secpP) (x : ZMod secpP)
      (secpW.slope (x : ZMod secpP) (x : ZMod secpP) (y : ZMod secpP) (y : ZMod secpP)) =
      (x' : ZMod secpP) := by
    rw [hslope]
    simp only [secpW, WeierstrassCurve.Affine.addX]
    linear_combination hz2
  have hy' : secpW.addY (x : ZMod secpP) (x : ZMod secpP) (y : ZMod secpP)
      (secpW.slope (x : ZMod secpP) (x : ZMod secpP) (y : ZMod secpP) (y : ZMod secpP)) =
      (y' : ZMod secpP) := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hx', hslope]
    simp only [secpW, WeierstrassCurve.Affine.negY]
    linear_combination -hz3
  have hns : secpW.Nonsingular (x : ZMod secpP) (y : ZMod secpP) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq
  have haddNs := WeierstrassCurve.Affine.nonsingular_add hns hns (fun h => hy_ne h.2)
  have heq' : secpW.Equation (x' : ZMod secpP) (y' : ZMod secpP) := by
    rw [← hx', ← hy']
    exact haddNs.1
  refine ⟨heq', ?_⟩
  simp only [WeierstrassCurve.Affine.Point.mk]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx', hy'⟩

private theorem addStep_sound {x1 y1 x2 y2 x3 y3 lam : ℕ}
    (heq1 : secpW.Equation (x1 : ZMod secpP) (y1 : ZMod secpP))
    (heq2 : secpW.Equation (x2 : ZMod secpP) (y2 : ZMod secpP))
    (hv : addStepValid x1 y1 x2 y2 x3 y3 lam = true) :
    ∃ heq3 : secpW.Equation (x3 : ZMod secpP) (y3 : ZMod secpP),
      WeierstrassCurve.Affine.Point.mk heq1 + WeierstrassCurve.Affine.Point.mk heq2 =
        WeierstrassCurve.Affine.Point.mk heq3 := by
  simp only [addStepValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨hxnem, h1m⟩, h2m⟩, h3m⟩
  have hxne : (x1 : ZMod secpP) ≠ (x2 : ZMod secpP) := zmod_ne_of_mod_ne hxnem
  have hz1 : (x2 : ZMod secpP) * (lam : ZMod secpP) + (y1 : ZMod secpP) =
      (x1 : ZMod secpP) * (lam : ZMod secpP) + (y2 : ZMod secpP) := by
    have := nat_eq_zmod_of_mod_eq h1m; push_cast at this; linear_combination this
  have hz2 : (lam : ZMod secpP) * (lam : ZMod secpP) =
      (x3 : ZMod secpP) + (x1 : ZMod secpP) + (x2 : ZMod secpP) := by
    have := nat_eq_zmod_of_mod_eq h2m; push_cast at this; linear_combination this
  have hz3 : (y3 : ZMod secpP) + (y1 : ZMod secpP) + (lam : ZMod secpP) * (x3 : ZMod secpP) =
      (lam : ZMod secpP) * (x1 : ZMod secpP) := by
    have := nat_eq_zmod_of_mod_eq h3m; push_cast at this; linear_combination this
  have hslope : secpW.slope (x1 : ZMod secpP) (x2 : ZMod secpP) (y1 : ZMod secpP) (y2 : ZMod secpP) =
      (lam : ZMod secpP) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hxne, div_eq_iff (sub_ne_zero.mpr hxne)]
    linear_combination hz1
  have hx3 : secpW.addX (x1 : ZMod secpP) (x2 : ZMod secpP)
      (secpW.slope (x1 : ZMod secpP) (x2 : ZMod secpP) (y1 : ZMod secpP) (y2 : ZMod secpP)) =
      (x3 : ZMod secpP) := by
    rw [hslope]
    simp only [secpW, WeierstrassCurve.Affine.addX]
    linear_combination hz2
  have hy3 : secpW.addY (x1 : ZMod secpP) (x2 : ZMod secpP) (y1 : ZMod secpP)
      (secpW.slope (x1 : ZMod secpP) (x2 : ZMod secpP) (y1 : ZMod secpP) (y2 : ZMod secpP)) =
      (y3 : ZMod secpP) := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hx3, hslope]
    simp only [secpW, WeierstrassCurve.Affine.negY]
    linear_combination -hz3
  have hns1 := WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq1
  have hns2 := WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq2
  have haddNs := WeierstrassCurve.Affine.nonsingular_add hns1 hns2 (fun h => hxne h.1)
  have heq3 : secpW.Equation (x3 : ZMod secpP) (y3 : ZMod secpP) := by
    rw [← hx3, ← hy3]
    exact haddNs.1
  refine ⟨heq3, ?_⟩
  simp only [WeierstrassCurve.Affine.Point.mk]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx3, hy3⟩

private theorem checkChain_sound (steps : List (Bool × ℕ × ℕ × ℕ)) :
    ∀ (curX curY curN endX endY endN : ℕ)
      (heq : secpW.Equation (curX : ZMod secpP) (curY : ZMod secpP)),
      curN • secpG = WeierstrassCurve.Affine.Point.mk heq →
      checkChain curX curY curN steps endX endY endN = true →
      ∃ heqEnd : secpW.Equation (endX : ZMod secpP) (endY : ZMod secpP),
        endN • secpG = WeierstrassCurve.Affine.Point.mk heqEnd := by
  induction steps with
  | nil =>
    intro curX curY curN endX endY endN heq hpt hchk
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hx, hy⟩, hn⟩
    have hxz : (curX : ZMod secpP) = (endX : ZMod secpP) := nat_eq_zmod_of_mod_eq hx
    have hyz : (curY : ZMod secpP) = (endY : ZMod secpP) := nat_eq_zmod_of_mod_eq hy
    have heqEnd : secpW.Equation (endX : ZMod secpP) (endY : ZMod secpP) := by
      rwa [← hxz, ← hyz]
    refine ⟨heqEnd, ?_⟩
    rw [← hn, hpt]
    simp only [WeierstrassCurve.Affine.Point.mk, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hxz, hyz⟩
  | cons hd tl ih =>
    rcases hd with ⟨isAdd, nx, ny, lam⟩
    intro curX curY curN endX endY endN heq hpt hchk
    cases isAdd with
    | false =>
      simp only [checkChain, Bool.and_eq_true] at hchk
      obtain ⟨heq', hstep⟩ := dblStep_sound heq hchk.1
      have hpt' : (2 * curN) • secpG = WeierstrassCurve.Affine.Point.mk heq' := by
        rw [two_mul, add_nsmul, hpt, hstep]
      exact ih nx ny (2 * curN) endX endY endN heq' hpt' hchk.2
    | true =>
      simp only [checkChain, Bool.and_eq_true] at hchk
      obtain ⟨heq', hstep⟩ := addStep_sound heq secpG_eq hchk.1
      have hpt' : (curN + 1) • secpG = WeierstrassCurve.Affine.Point.mk heq' := by
        rw [add_nsmul, one_nsmul, hpt]
        exact hstep
      exact ih nx ny (curN + 1) endX endY endN heq' hpt' hchk.2

/-- **Kernel-checked proof that `2 • secpR_pt = secpG` on `secpW`.** -/
theorem two_smul_secpR_pt : 2 • secpR_pt = secpG := by
  have hv : dblStepValid secpR secpRy secpGx secpGy secpRLam = true := by decide +kernel
  obtain ⟨heq', hstep⟩ := dblStep_sound secpR_eq hv
  rw [two_nsmul]
  exact hstep

/-- **Kernel-checked proof that `secpQ • secpG = 0` on `secpW`.** -/
theorem secpQ_smul_secpG : secpQ • secpG = 0 := by
  have hchk : checkChain secpGx secpGy 1 secpQMinus1Chain secpGx (secpP - secpGy) (secpQ - 1) =
      true := by decide +kernel
  obtain ⟨heqEnd, hptEnd⟩ := checkChain_sound secpQMinus1Chain secpGx secpGy 1
    secpGx (secpP - secpGy) (secpQ - 1) secpG_eq (one_nsmul secpG) hchk
  have hGy_le : secpGy ≤ secpP := by decide +kernel
  have hnegY : ((secpP - secpGy : ℕ) : ZMod secpP) = -(secpGy : ZMod secpP) := by
    rw [Nat.cast_sub hGy_le, ZMod.natCast_self, zero_sub]
  have hnegG : WeierstrassCurve.Affine.Point.mk heqEnd = -secpG := by
    change WeierstrassCurve.Affine.Point.some _ _ _ = -(WeierstrassCurve.Affine.Point.some _ _ _)
    rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨rfl, by rw [secpW_negY]; exact hnegY⟩
  have hqpos : 1 ≤ secpQ := by decide +kernel
  calc secpQ • secpG
      = ((secpQ - 1) + 1) • secpG := by rw [Nat.sub_add_cancel hqpos]
    _ = (secpQ - 1) • secpG + secpG := by rw [add_nsmul, one_nsmul]
    _ = -secpG + secpG := by rw [hptEnd, hnegG]
    _ = 0 := neg_add_cancel secpG

/-! ### Proof that `secpW.Point` has no 2-torsion (`-7` is a cubic non-residue mod `secpP`) -/

private theorem secpW_no_two_torsion (P : secpW.Point) (h : 2 • P = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y hns =>
    exfalso
    have hadd : WeierstrassCurve.Affine.Point.some x y hns +
        WeierstrassCurve.Affine.Point.some x y hns = 0 := by
      simpa [two_nsmul] using h
    have hneg : WeierstrassCurve.Affine.Point.some x y hns =
        -(WeierstrassCurve.Affine.Point.some x y hns) := eq_neg_of_add_eq_zero_left hadd
    simp only [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq,
      secpW_negY] at hneg
    have h2y : (2 : ZMod secpP) * y = 0 := by linear_combination hneg.2
    have hy0 : y = 0 := (mul_eq_zero.mp h2y).resolve_left secpP_two_ne_zero
    have heq := (secpW_equation_iff x y).mp hns.1
    rw [hy0] at heq
    have hx3 : x ^ 3 = ((secpP - 7 : ℕ) : ZMod secpP) := by
      have h7le : 7 ≤ secpP := by decide +kernel
      rw [Nat.cast_sub h7le, ZMod.natCast_self, zero_sub]
      linear_combination -heq
    have hxne : x ≠ 0 := by
      intro hx0
      rw [hx0] at heq
      have h7 : ((7 : ℕ) : ZMod secpP) = 0 := by
        have : (7 : ZMod secpP) = 0 := by linear_combination -heq
        simpa using this
      have hdvd : secpP ∣ 7 := (ZMod.natCast_eq_zero_iff 7 secpP).mp h7
      exact (by decide +kernel : ¬ (secpP ∣ 7)) hdvd
    let e := (secpP - 1) / 3
    have h3e : 3 * e = secpP - 1 := by decide +kernel
    have hpow1 : ((secpP - 7 : ℕ) : ZMod secpP) ^ e = 1 := by
      rw [← hx3, ← pow_mul, h3e]
      exact ZMod.pow_card_sub_one_eq_one hxne
    have hmp : modPow (secpP - 7) e secpP ≠ 1 := by decide +kernel
    have hval : ((secpP - 7 : ℕ) ^ e) % secpP = 1 % secpP := by
      have hcast : (((secpP - 7 : ℕ) ^ e : ℕ) : ZMod secpP) = ((1 : ℕ) : ZMod secpP) := by
        rw [Nat.cast_pow, Nat.cast_one]
        exact hpow1
      exact (ZMod.natCast_eq_natCast_iff' ((secpP - 7) ^ e) 1 secpP).mp hcast
    rw [← modPow_eq] at hval
    have h1mod : 1 % secpP = 1 := by decide +kernel
    rw [h1mod] at hval
    exact hmp hval

/-! ### Prime-order cyclic subgroup `Secp256k1Subgroup` and `Module (ZMod secpQ)` -/

/-- The prime-order cyclic subgroup `⟨G⟩ ⊆ secpW.Point` of order `secpQ`. -/
abbrev Secp256k1Subgroup : Type := AddSubgroup.zmultiples secpG

theorem secpQ_smul_sub (U : Secp256k1Subgroup) : secpQ • U = 0 := by
  obtain ⟨u, k, rfl⟩ := U
  apply Subtype.ext
  change secpQ • (k • secpG) = (0 : secpW.Point)
  rw [← natCast_zsmul, smul_comm, natCast_zsmul, secpQ_smul_secpG, zsmul_zero]

private theorem nsmul_mod_secpQ (n : ℕ) (U : Secp256k1Subgroup) :
    (n % secpQ) • U = n • U := by
  have hdiv := Nat.div_add_mod n secpQ
  conv_rhs => rw [← hdiv, add_nsmul, mul_comm, mul_nsmul, secpQ_smul_sub, zero_add]

/-- `ZMod secpQ`-module structure on `Secp256k1Subgroup`. -/
instance instModuleZModSecpQ : Module (ZMod secpQ) Secp256k1Subgroup where
  smul c U := c.val • U
  one_smul U := by
    have h1 : (1 : ZMod secpQ).val = 1 := ZMod.val_one secpQ
    change (1 : ZMod secpQ).val • U = U
    rw [h1, one_nsmul]
  mul_smul a b U := by
    change (a * b).val • U = a.val • (b.val • U)
    rw [ZMod.val_mul, nsmul_mod_secpQ, mul_comm, mul_nsmul]
  smul_zero a := by
    change a.val • (0 : Secp256k1Subgroup) = 0
    exact nsmul_zero _
  smul_add a U V := by
    change a.val • (U + V) = a.val • U + a.val • V
    exact smul_add _ _ _
  add_smul a b U := by
    change (a + b).val • U = a.val • U + b.val • U
    rw [ZMod.val_add, nsmul_mod_secpQ, add_nsmul]
  zero_smul U := by
    change (0 : ZMod secpQ).val • U = 0
    simp

/-- The generator `G` inside `Secp256k1Subgroup`. -/
def secpG_sub : Secp256k1Subgroup := ⟨secpG, AddSubgroup.mem_zmultiples secpG⟩

theorem secpG_sub_ne_zero : secpG_sub ≠ 0 := by
  intro h
  exact secpG_ne_zero (congrArg Subtype.val h)

theorem smul_secpG_sub_surjective :
    Function.Surjective (fun c : ZMod secpQ => c • secpG_sub) := by
  rintro ⟨u, k, rfl⟩
  refine ⟨(k : ZMod secpQ), ?_⟩
  apply Subtype.ext
  change ((k : ZMod secpQ).val) • secpG = k • secpG
  have h1 : ((k : ZMod secpQ).val : ℤ) • secpG = k • secpG := by
    have hdvd : (secpQ : ℤ) ∣ (((k : ZMod secpQ).val : ℤ) - k) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    obtain ⟨m, hm⟩ := hdvd
    have heq : ((k : ZMod secpQ).val : ℤ) = k + (secpQ : ℤ) * m := by omega
    rw [heq, add_zsmul, mul_comm, mul_zsmul, natCast_zsmul, secpQ_smul_secpG, zsmul_zero, add_zero]
  rw [← natCast_zsmul]
  exact h1

/-- `Secp256k1Subgroup` is finite (in bijection with `ZMod secpQ`). -/
noncomputable instance instFintypeSecp256k1Subgroup : Fintype Secp256k1Subgroup :=
  Fintype.ofBijective (fun c : ZMod secpQ => c • secpG_sub)
    ⟨smul_gen_injective secpG_sub_ne_zero, smul_secpG_sub_surjective⟩

/-- The x-coordinate map `xcoord(U) = X(U) mod secpQ` on `Secp256k1Subgroup`. -/
def secpXc (U : Secp256k1Subgroup) : ZMod secpQ :=
  match U.val with
  | .zero => 0
  | .some x _ _ => (x.val : ZMod secpQ)

theorem secpXc_neg (U : Secp256k1Subgroup) : secpXc (-U) = secpXc U := by
  rcases U with ⟨u, hu⟩
  cases u with
  | zero => rfl
  | some x y h =>
    change secpXc ⟨-WeierstrassCurve.Affine.Point.some x y h, _⟩ =
      secpXc ⟨WeierstrassCurve.Affine.Point.some x y h, hu⟩
    simp [secpXc, WeierstrassCurve.Affine.Point.neg_some]

/-! ### Exact fiber bound (`≤ 4` if `x < p - q`, else `≤ 2`) and `CurveData` instance -/

open scoped Classical in
private theorem card_filter_xcoord_eq (X : ZMod secpP) :
    (univ.filter fun U : Secp256k1Subgroup =>
      ∃ y h, U.val = WeierstrassCurve.Affine.Point.some X y h).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨U₁, hU₁, U₂, hU₂, U₃, hU₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU₁ hU₂ hU₃
  obtain ⟨y₁, h₁, e₁⟩ := hU₁
  obtain ⟨y₂, h₂, e₂⟩ := hU₂
  obtain ⟨y₃, h₃, e₃⟩ := hU₃
  have h21 : U₂ = U₁ ∨ U₂ = -U₁ := by
    have := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h₂) (h₂ := h₁)).mp rfl
    rcases this with h | h
    · left; exact Subtype.ext (e₂.trans (h.trans e₁.symm))
    · right; exact Subtype.ext (e₂.trans (h.trans (congrArg Neg.neg e₁.symm)))
  have h31 : U₃ = U₁ ∨ U₃ = -U₁ := by
    have := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h₃) (h₂ := h₁)).mp rfl
    rcases this with h | h
    · left; exact Subtype.ext (e₃.trans (h.trans e₁.symm))
    · right; exact Subtype.ext (e₃.trans (h.trans (congrArg Neg.neg e₁.symm)))
  rcases h21 with rfl | rfl
  · exact h12 rfl
  · rcases h31 with rfl | rfl
    · exact h13 rfl
    · exact h23 rfl

private theorem secpP_lt_two_secpQ : secpP < 2 * secpQ := by decide +kernel

open scoped Classical in
/-- Explicit `CurveData secpQ Secp256k1Subgroup` instance for the actual secp256k1 curve. -/
noncomputable def secp256k1CurveData : CurveData secpQ Secp256k1Subgroup where
  G := secpG_sub
  G_ne_zero := secpG_sub_ne_zero
  xc := secpXc
  xc_neg := secpXc_neg
  c := secpP - secpQ
  fib x := univ.filter fun U : Secp256k1Subgroup => U ≠ 0 ∧ secpXc U = x
  mem_fib U hU := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact hU
  card_fib x := by
    let S (X : ZMod secpP) : Finset Secp256k1Subgroup :=
      univ.filter fun U => ∃ y h, U.val = WeierstrassCurve.Affine.Point.some X y h
    have hX_val : ∀ U : Secp256k1Subgroup, U ≠ 0 → secpXc U = x →
        ∃ (X : ZMod secpP) (y : ZMod secpP) (h : secpW.Nonsingular X y),
          U.val = WeierstrassCurve.Affine.Point.some X y h ∧
          (X = (x.val : ZMod secpP) ∨ (x.val < secpP - secpQ ∧ X = ((x.val + secpQ : ℕ) : ZMod secpP))) := by
      intro U hU hxU
      rcases U with ⟨u, hu⟩
      cases u with
      | zero => exact absurd (Subtype.ext rfl) hU
      | some X y h =>
        refine ⟨X, y, h, rfl, ?_⟩
        have hmod : X.val % secpQ = x.val := by
          change (X.val : ZMod secpQ) = x at hxU
          rw [← hxU, ZMod.val_natCast]
        have hXlt : X.val < secpP := ZMod.val_lt X
        have hdiv : X.val / secpQ < 2 :=
          Nat.div_lt_of_lt_mul (lt_trans hXlt (by rw [mul_comm]; exact secpP_lt_two_secpQ))
        have hdecomp := Nat.div_add_mod X.val secpQ
        rw [hmod] at hdecomp
        have hqcases : X.val / secpQ = 0 ∨ X.val / secpQ = 1 := by
          generalize X.val / secpQ = q at hdiv ⊢
          omega
        rcases hqcases with h0 | h1
        · left
          rw [h0, mul_zero, zero_add] at hdecomp
          rw [hdecomp, ZMod.natCast_zmod_val]
        · right
          rw [h1, mul_one] at hdecomp
          have hXv : X.val = x.val + secpQ := by omega
          refine ⟨by omega, ?_⟩
          rw [← hXv, ZMod.natCast_zmod_val]
    split_ifs with hlt
    · have hsub : (univ.filter fun U : Secp256k1Subgroup => U ≠ 0 ∧ secpXc U = x) ⊆
          S (x.val : ZMod secpP) ∪ S ((x.val + secpQ : ℕ) : ZMod secpP) := by
        intro U hU
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
        obtain ⟨X, y, h, hu, hX⟩ := hX_val U hU.1 hU.2
        rw [Finset.mem_union]
        rcases hX with rfl | ⟨_, rfl⟩
        · left
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨y, h, hu⟩
        · right
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨y, h, hu⟩
      calc (univ.filter fun U : Secp256k1Subgroup => U ≠ 0 ∧ secpXc U = x).card
          ≤ (S (x.val : ZMod secpP) ∪ S ((x.val + secpQ : ℕ) : ZMod secpP)).card := card_le_card hsub
        _ ≤ (S (x.val : ZMod secpP)).card + (S ((x.val + secpQ : ℕ) : ZMod secpP)).card :=
            card_union_le _ _
        _ ≤ 2 + 2 := add_le_add (card_filter_xcoord_eq _) (card_filter_xcoord_eq _)
        _ = 4 := rfl
    · have hsub : (univ.filter fun U : Secp256k1Subgroup => U ≠ 0 ∧ secpXc U = x) ⊆
          S (x.val : ZMod secpP) := by
        intro U hU
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
        obtain ⟨X, y, h, hu, hX⟩ := hX_val U hU.1 hU.2
        rcases hX with rfl | ⟨hbad, _⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨y, h, hu⟩
        · exact absurd hbad hlt
      exact (card_le_card hsub).trans (card_filter_xcoord_eq _)

/-- `(secpQ + 1) / 2`, the representative of `2⁻¹` in `ZMod secpQ`. -/
def secpHalfQ : ℕ := (secpQ + 1) / 2

theorem secpHalfQ_zmod : (secpHalfQ : ZMod secpQ) = (2 : ZMod secpQ)⁻¹ := by
  have h2 : (2 : ZMod secpQ) ≠ 0 := two_ne_zero_zmod secpQ_ne_two
  have hmul : (2 : ZMod secpQ) * (secpHalfQ : ZMod secpQ) = 1 := by
    have hnat : (2 * secpHalfQ) % secpQ = 1 % secpQ := by decide +kernel
    have hcast := (ZMod.natCast_eq_natCast_iff' (2 * secpHalfQ) 1 secpQ).mpr hnat
    simpa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hcast
  calc (secpHalfQ : ZMod secpQ)
      = (2 : ZMod secpQ)⁻¹ * ((2 : ZMod secpQ) * (secpHalfQ : ZMod secpQ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    _ = (2 : ZMod secpQ)⁻¹ := by rw [hmul, mul_one]

/-- **Kernel-checked proof that `secp256k1CurveData.r.val = secpR`:**
    follows from `2 • secpR_pt = secpG`, `secpQ • secpG = 0`, and 2-torsion-freeness of `secpW`. -/
theorem secp256k1CurveData_r_val : secp256k1CurveData.r.val = secpR := by
  have hR_sub : secp256k1CurveData.R = (secpHalfQ : ZMod secpQ) • secpG_sub := by
    change (2⁻¹ : ZMod secpQ) • secpG_sub = _
    rw [secpHalfQ_zmod]
  have hR_val : secp256k1CurveData.R.val = secpHalfQ • secpG := by
    have h := congrArg Subtype.val hR_sub
    change secp256k1CurveData.R.val = (secpHalfQ : ZMod secpQ).val • secpG at h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by decide +kernel)] at h
    exact h
  have h2half : 2 * secpHalfQ = secpQ + 1 := by decide +kernel
  have h2R : 2 • secp256k1CurveData.R.val = secpG := by
    rw [hR_val, ← mul_nsmul, mul_comm, h2half, add_nsmul, one_nsmul, secpQ_smul_secpG, zero_add]
  have hdiff : 2 • (secp256k1CurveData.R.val - secpR_pt) = 0 := by
    rw [two_nsmul, sub_add_sub_comm, ← two_nsmul, ← two_nsmul, h2R, two_smul_secpR_pt, sub_self]
  have hpt : secp256k1CurveData.R.val = secpR_pt :=
    sub_eq_zero.mp (secpW_no_two_torsion _ hdiff)
  have hxc : secp256k1CurveData.r = (((secpR : ZMod secpP).val : ℕ) : ZMod secpQ) := by
    change secpXc secp256k1CurveData.R = _
    unfold secpXc
    rw [hpt]
    rfl
  have hr_lt_p : secpR < secpP := by decide +kernel
  have hr_val_p : (secpR : ZMod secpP).val = secpR := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt_p]
  rw [hxc, hr_val_p, ZMod.val_natCast, Nat.mod_eq_of_lt secpR_lt]

theorem secp256k1CurveData_c : secp256k1CurveData.c = secpP - secpQ := rfl

/-! ### Unconditional secp256k1 theorems (no `CurveData` or `[Fact secpQ.Prime]` hypotheses) -/

open scoped Classical in
/-- **Unconditional Lemma 1 for secp256k1:** no `CurveData` or `[Fact secpQ.Prime]` assumptions. -/
theorem lemma1_secp_unconditional (D : ℕ) (s : ZMod secpQ)
    (y0 y1 : Fin 256 → ZMod secpQ) :
    (univ.filter fun z : ZMod secpQ × ZMod secpQ =>
        RelaxedAccepts secp256k1CurveData D s y0 y1 z.1 z.2).card
      ≤ accNum D :=
  lemma1_secp secp256k1CurveData secp256k1CurveData_r_val secp256k1CurveData_c D s y0 y1

open scoped Classical in
/-- **Unconditional PQSB-segwit without pins (Appendix B) for secp256k1.** -/
theorem segwit_nopins_secp_unconditional {h : ℕ} (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin h → ZMod secpQ) (y0 y1 : Fin h → Fin 256 → ZMod secpQ) :
    (univ.filter fun z : Fin (h + 1) → ZMod secpQ =>
        ∃ σ : Fin h ↪ Fin h,
          ∀ i, RelaxedAccepts secp256k1CurveData (D i) (s (σ i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card
      ≤ segwitNopinsNum D :=
  segwit_nopins_secp secp256k1CurveData secp256k1CurveData_r_val secp256k1CurveData_c
    D hD s y0 y1

open scoped Classical in
/-- **Unconditional PQSB-legacy search bound (Section 6.2.2) for secp256k1.** -/
theorem legacy_search_bound_secp_unconditional {k : ℕ} (D : Fin k → ℕ)
    (s : Fin k → ZMod secpQ)
    {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] [Nonempty W]
    (y0 y1 : W → Fin k → Fin 256 → ZMod secpQ)
    (strat : Strategy X ((Fin k → ZMod secpQ × ZMod secpQ) × W)) (Q : ℕ) (hQ : strat.depth ≤ Q) :
    ((univ.filter fun H : X → (Fin k → ZMod secpQ × ZMod secpQ) × W =>
        Strategy.hits (fun _ => legacyAccept secp256k1CurveData D s y0 y1) H strat).card : ℚ)
        / Fintype.card (X → (Fin k → ZMod secpQ × ZMod secpQ) × W)
      ≤ (Q + 1) * ∏ i, (pD secp256k1CurveData (D i) + DeltaD secp256k1CurveData (D i)) := by
  have hfr := secp256k1CurveData.fiber_r secpQ_ne_two
    (by rw [secp256k1CurveData_c, secp256k1CurveData_r_val]; exact secpR_ge.1)
  have hneg : secp256k1CurveData.c ≤ (-secp256k1CurveData.r).val := by
    rw [secp256k1CurveData_c, neg_r_val secp256k1CurveData secp256k1CurveData_r_val]
    exact secpR_ge.2
  exact legacy_search_bound secp256k1CurveData secpQ_ne_two hfr hneg D s y0 y1 strat Q hQ

open scoped Classical in
/-- **Unconditional PQSB-segwit 113-commitment tagged forgery bound for secp256k1.** -/
theorem tagged_secp_unconditional (D : Fin 8 → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin 113 → ZMod secpQ) (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ)
    (G Tg : Finset (Fin 113)) :
    (univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, IsTagArrangement 113 G Tg f g ∧
          ∀ i, RelaxedAccepts secp256k1CurveData (D i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card
      ≤ arrNum (tagArrangementCount 113 G Tg) D :=
  tagged_secp secp256k1CurveData secp256k1CurveData_r_val secp256k1CurveData_c D hD s y0 y1 G Tg

open scoped Classical in
/-- **Unconditional 64-bit PQSB-segwit 113-commitment forgery bound (`α < 2^(-63.999)`).** -/
theorem tag113_forgery_64_unconditional (s : Fin 113 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 113))
    (hA : tagArrangementCount 113 G Tg ≤ 1) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, IsTagArrangement 113 G Tg f g ∧
          ∀ i, RelaxedAccepts secp256k1CurveData (tag113D64 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 63999 < 1 :=
  tag113_forgery_64 secp256k1CurveData secp256k1CurveData_r_val secp256k1CurveData_c s y0 y1 G Tg hA

open scoped Classical in
/-- **Unconditional 72-bit PQSB-segwit 113-commitment forgery bound (`α < 2^(-71.999)`).** -/
theorem tag113_forgery_72_unconditional (s : Fin 113 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 113))
    (hA : tagArrangementCount 113 G Tg ≤ 1) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, IsTagArrangement 113 G Tg f g ∧
          ∀ i, RelaxedAccepts secp256k1CurveData (tag113D72 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 71999 < 1 :=
  tag113_forgery_72 secp256k1CurveData secp256k1CurveData_r_val secp256k1CurveData_c s y0 y1 G Tg hA

open scoped Classical in
/-- **Unconditional 80-bit PQSB-segwit 113-commitment forgery bound (`α < 2^(-79.999)`).** -/
theorem tag113_forgery_80_unconditional (s : Fin 113 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 113))
    (hA : tagArrangementCount 113 G Tg ≤ 1) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, IsTagArrangement 113 G Tg f g ∧
          ∀ i, RelaxedAccepts secp256k1CurveData (pptD80 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79999 < 1 :=
  tag113_forgery_80 secp256k1CurveData secp256k1CurveData_r_val secp256k1CurveData_c s y0 y1 G Tg hA

open scoped Classical in
/-- **Unconditional 88-bit PQSB-segwit 113-commitment forgery bound (`α < 2^(-87.999)`).** -/
theorem tag113_forgery_88_unconditional (s : Fin 113 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 113))
    (hA : tagArrangementCount 113 G Tg ≤ 1) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, IsTagArrangement 113 G Tg f g ∧
          ∀ i, RelaxedAccepts secp256k1CurveData (pptD88 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 87999 < 1 :=
  tag113_forgery_88 secp256k1CurveData secp256k1CurveData_r_val secp256k1CurveData_c s y0 y1 G Tg hA

open scoped Classical in
/-- **Unconditional 95-bit (`μ ≤ 2`) PQSB-segwit 113-commitment forgery bound (`α < 2^(-94.999)`).** -/
theorem tag113_forgery_95_unconditional (s : Fin 113 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 113))
    (hA : tagArrangementCount 113 G Tg ≤ 2) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, IsTagArrangement 113 G Tg f g ∧
          ∀ i, RelaxedAccepts secp256k1CurveData (pptD96 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 94999 < 1 :=
  tag113_forgery_95 secp256k1CurveData secp256k1CurveData_r_val secp256k1CurveData_c s y0 y1 G Tg hA

open scoped Classical in
/-- **Unconditional 96-bit (`μ ≤ 1`) PQSB-segwit 113-commitment forgery bound (`α < 2^(-95.999)`).** -/
theorem tag113_forgery_96_unconditional (s : Fin 113 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 113))
    (hA : tagArrangementCount 113 G Tg ≤ 1) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, IsTagArrangement 113 G Tg f g ∧
          ∀ i, RelaxedAccepts secp256k1CurveData (pptD96 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 95999 < 1 :=
  tag113_forgery_96 secp256k1CurveData secp256k1CurveData_r_val secp256k1CurveData_c s y0 y1 G Tg hA

end PQSB
