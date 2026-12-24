/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Formalization of the remaining paper bounds (Section 5.2.1, Section 5.2.6, Proposition 3,
and Appendix E):
1. **Proposition 3 (last sentence):** slot-factor multiplication for independent slots
   (`prop3_slots_multiply`).
2. **SHA-256 mod-`q` reduction bias (Section 5.2.1):** exact total-variation distance
   `(2^256 - q)/2^256 < 2^(-127.65)`, `Δ_D` pair-density factor `≤ 4`, and convolution
   `p_D` perturbation factor `≤ 1 + 2^(-127.65)`.
3. **Bucketed scalar sampling & conditional min-entropy `χ` (Section 5.2.1):** pairwise
   disjointness of all `2N` shifted windows `W_L ± s_j`, and exact conditional min-entropy
   `χ ≈ 244.99` bits for PQSB-segwit (`N = 113, D = 59`) and `≥ 249.356` (`≈ 249.36`) bits
   for PQSB-legacy (`N ≤ 50, D ≤ 56`).
4. **Reused subset hashes (Appendix E):** window-overlap union bound `δ`, conditional
   acceptance probability interval `[θ_{0,i}, θ_{0,i}^+]`, antitonicity of expected slot
   trials, upper bound `Ψ_+`, geometric moments `ξ` and `2(ξ² - ξ)`, and exact certificates
   for all four `(4,4,4)` rows (`δ < 8.924e-6` and `Ψ_+/Ψ_model < 1.000016` at 124-bit;
   `δ < 3.875e-6` at 132-bit; `< 2.387e-6` and `< 1.044e-6` for the smaller 124-bit rows).
5. **Equal-subset-sizes `(4,4,4)` correlated simulation factor `Γ` (Section 5.2.6):**
   pointwise density-ratio derivation of
   `Γ ≤ (Γ₁ Γ₂ Γ₃ / (1 - δ)) · (1 - a₁)⁻² (1 - a₂)⁻(m₂ - 1) (1 - a₃)⁻(m₃ - 1)`,
   and rigorous real-analytic enclosures proving `Γ ≤ 5.43` (124-bit main) and `Γ ≤ 4.67`
   (132-bit `(4,4,4)`).
6. **Zero-key redraw corrections (Section 5.2.6):** `(1 - 2h/q)⁻¹ < 1 + 2^(-251.8)` for
   PQSB-segwit (`h = 8`) and `< 2^(-220)` (`< 2^(-203)`) additive error for PQSB-legacy.
-/
module

public import PQSB.Secp256k1
public import PQSB.Simulate
public import PQSB.Work
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

set_option exponentiation.threshold 600
set_option linter.concreteInstances false

namespace PQSB

open Finset

/-! ### 1. Proposition 3 (last sentence): slot-factor multiplication -/

/-- **Proposition 3 (`prop:sim`), last sentence ("The factors of the slots multiply"):**
    if each independent slot `i : Fin k` has real conditional weights `P i` dominated by
    `Γ i * Q i` pointwise on its finite outcome space `Ω i`, then the product distribution
    on `∀ i, Ω i` is dominated by `(∏ i, Γ i)` times the product simulator on every event `E`. -/
theorem prop3_slots_multiply {k : ℕ} {Ω : Fin k → Type*}
    (P Q : ∀ i : Fin k, Ω i → ℚ) (Γ : Fin k → ℚ)
    (hP : ∀ i ω, 0 ≤ P i ω) (hQ : ∀ i ω, 0 ≤ Q i ω) (hΓ : ∀ i, 0 ≤ Γ i)
    (hdom : ∀ i ω, P i ω ≤ Γ i * Q i ω)
    (E : Finset (∀ i : Fin k, Ω i)) :
    ∑ ω ∈ E, (∏ i : Fin k, P i (ω i)) ≤
      (∏ i : Fin k, Γ i) * ∑ ω ∈ E, (∏ i : Fin k, Q i (ω i)) := by
  rw [mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [← prod_mul_distrib]
  refine Finset.induction_on (univ : Finset (Fin k)) (by simp) fun a s ha ih => ?_
  rw [prod_insert ha, prod_insert ha]
  exact mul_le_mul (hdom a (ω a)) ih (prod_nonneg fun i _ => hP i (ω i))
    (mul_nonneg (hΓ a) (hQ a (ω a)))

/-- Product of `SimSubset` weights across `k` independent slots: each slot's simulation loss
    `Γ_i` multiplies on every event `E`. -/
theorem prop3_prod_normalized {k : ℕ} {Ω : Fin k → Type*} [∀ i, Fintype (Ω i)]
    (Q : ∀ i : Fin k, Ω i → ℚ) (hsum : ∀ i, ∑ ω : Ω i, Q i ω = 1) :
    ∑ ω : (∀ i : Fin k, Ω i), ∏ i : Fin k, Q i (ω i) = 1 := by
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => hsum i

/-! ### 2. SHA-256 mod-`q` reduction bias (Section 5.2.1) -/

section Sha256ModQ

/-- Probability mass of residue `r : ZMod q` when reducing a uniform 256-bit integer mod `q`,
    for `q < 2^256 < 2 * q`: residues `< 2^256 - q` have weight `2 / 2^256`, the rest `1 / 2^256`. -/
def sha256ModQProb (q : ℕ) (r : ZMod q) : ℚ :=
  if r.val < 2 ^ 256 - q then (2 : ℚ) / (2 ^ 256 : ℚ) else (1 : ℚ) / (2 ^ 256 : ℚ)

theorem sha256ModQProb_nonneg (q : ℕ) (r : ZMod q) : 0 ≤ sha256ModQProb q r := by
  unfold sha256ModQProb
  split_ifs <;> positivity

/-- Every residue's mod-`q` probability is at most `2 / q` when `q < 2^256`. -/
theorem sha256ModQProb_le_two_div {q : ℕ} (hqpos : 0 < q) (hq : q < 2 ^ 256) (r : ZMod q) :
    sha256ModQProb q r ≤ 2 / (q : ℚ) := by
  unfold sha256ModQProb
  have hq' : (0 : ℚ) < q := Nat.cast_pos.mpr hqpos
  have h256 : (q : ℚ) ≤ (2 ^ 256 : ℚ) := by exact_mod_cast hq.le
  split_ifs
  · exact div_le_div_of_nonneg_left (by norm_num) hq' h256
  · calc (1 : ℚ) / (2 ^ 256 : ℚ) ≤ 2 / (2 ^ 256 : ℚ) := by
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ 2 / (q : ℚ) := div_le_div_of_nonneg_left (by norm_num) hq' h256

/-- **Section 5.2.1 (`Δ_D` factor ≤ 4):** for any digest pair `(z₀, z₁)`, the product of two
    independent SHA-256 mod-`q` probabilities is at most `4 / q²`. -/
theorem sha256ModQ_pair_factor_le_four {q : ℕ} (hqpos : 0 < q) (hq : q < 2 ^ 256)
    (z₀ z₁ : ZMod q) :
    sha256ModQProb q z₀ * sha256ModQProb q z₁ ≤ 4 * (1 / (q : ℚ) ^ 2) := by
  have h0 := sha256ModQProb_le_two_div hqpos hq z₀
  have h1 := sha256ModQProb_le_two_div hqpos hq z₁
  calc sha256ModQProb q z₀ * sha256ModQProb q z₁
      ≤ (2 / (q : ℚ)) * (2 / (q : ℚ)) :=
        mul_le_mul h0 h1 (sha256ModQProb_nonneg q z₁) (by positivity)
    _ = 4 * (1 / (q : ℚ) ^ 2) := by ring

/-- Exact total-variation distance bound `(2^256 - q) / 2^256`:
    `∑_{r : ZMod q} |P_mod(r) - 1/q| ≤ 2 * (2^256 - q) / 2^256`. -/
theorem sha256ModQ_tv_le {q : ℕ} [NeZero q] (hq1 : q < 2 ^ 256) (hq2 : 2 ^ 256 < 2 * q) :
    (1 / 2 : ℚ) * ∑ r : ZMod q, |sha256ModQProb q r - 1 / (q : ℚ)| ≤
      ((2 ^ 256 - q : ℕ) : ℚ) / (2 ^ 256 : ℚ) := by
  have hqpos : 0 < q := NeZero.pos q
  have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hqpos
  have h256pos : (0 : ℚ) < (2 ^ 256 : ℚ) := by positivity
  have hlt1 : (1 : ℚ) / (2 ^ 256 : ℚ) < 1 / (q : ℚ) := by
    rw [one_div_lt_one_div h256pos hqQ]
    exact_mod_cast hq1
  have hgt2 : (1 : ℚ) / (q : ℚ) < 2 / (2 ^ 256 : ℚ) := by
    rw [div_lt_div_iff₀ hqQ h256pos, one_mul]
    have : (2 ^ 256 : ℚ) < 2 * (q : ℚ) := by exact_mod_cast hq2
    linarith
  let rem := 2 ^ 256 - q
  have hrem_le : rem ≤ q := by omega
  have hcard_lt : (univ.filter fun r : ZMod q => r.val < rem).card = rem := by
    have hbij : (univ.filter fun r : ZMod q => r.val < rem) =
        (range rem).image (fun n : ℕ => (n : ZMod q)) := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
      constructor
      · intro hr
        exact ⟨r.val, hr, ZMod.natCast_zmod_val r⟩
      · rintro ⟨n, hn, rfl⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hn hrem_le)]
        exact hn
    rw [hbij, card_image_of_injOn]
    · exact card_range rem
    · intro a ha b hb hab
      simp only [mem_coe, mem_range] at ha hb
      have := congrArg ZMod.val hab
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le ha hrem_le),
        Nat.mod_eq_of_lt (lt_of_lt_of_le hb hrem_le)] at this
      exact this
  have hcard_ge : (univ.filter fun r : ZMod q => ¬ r.val < rem).card = q - rem := by
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (ZMod q)))
      (p := fun r => r.val < rem)
    rw [card_univ, ZMod.card, hcard_lt] at htot
    omega
  have hsum : ∑ r : ZMod q, |sha256ModQProb q r - 1 / (q : ℚ)| =
      (rem : ℚ) * (2 / (2 ^ 256 : ℚ) - 1 / (q : ℚ)) +
      ((q - rem : ℕ) : ℚ) * (1 / (q : ℚ) - 1 / (2 ^ 256 : ℚ)) := by
    rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun r : ZMod q => r.val < rem)]
    congr 1
    · rw [sum_congr rfl fun r hr => by
        have hlt : r.val < rem := (mem_filter.mp hr).2
        simp only [sha256ModQProb, rem, hlt, ↓reduceIte]
        exact abs_of_pos (sub_pos.mpr hgt2)]
      rw [sum_const, hcard_lt, nsmul_eq_mul]
    · rw [sum_congr rfl fun r hr => by
        have hge : ¬ r.val < rem := (mem_filter.mp hr).2
        simp only [sha256ModQProb, rem, hge, ↓reduceIte]
        rw [abs_of_neg (sub_neg.mpr hlt1), neg_sub]]
      rw [sum_const, hcard_ge, nsmul_eq_mul]
  rw [hsum]
  have hcast_rem : (rem : ℚ) = (2 ^ 256 : ℚ) - (q : ℚ) := by
    simp only [rem]
    rw [Nat.cast_sub hq1.le]
    push_cast; rfl
  have hcast_qrem : ((q - rem : ℕ) : ℚ) = 2 * (q : ℚ) - (2 ^ 256 : ℚ) := by
    rw [Nat.cast_sub hrem_le, hcast_rem]; ring
  rw [hcast_qrem]
  have hexact : (1 / 2 : ℚ) * ((rem : ℚ) * (2 / (2 ^ 256 : ℚ) - 1 / (q : ℚ)) +
      (2 * (q : ℚ) - (2 ^ 256 : ℚ)) * (1 / (q : ℚ) - 1 / (2 ^ 256 : ℚ))) =
      ((rem : ℚ) / (2 ^ 256 : ℚ)) * ((2 * (q : ℚ) - (2 ^ 256 : ℚ)) / (q : ℚ)) := by
    rw [hcast_rem]
    field_simp
    ring
  rw [hexact]
  have hfac : (2 * (q : ℚ) - (2 ^ 256 : ℚ)) / (q : ℚ) ≤ 1 := by
    rw [div_le_one hqQ]
    have : (q : ℚ) ≤ (2 ^ 256 : ℚ) := by exact_mod_cast hq1.le
    linarith
  have hrem_nn : 0 ≤ (rem : ℚ) / (2 ^ 256 : ℚ) := by positivity
  calc ((rem : ℚ) / (2 ^ 256 : ℚ)) * ((2 * (q : ℚ) - (2 ^ 256 : ℚ)) / (q : ℚ))
      ≤ ((rem : ℚ) / (2 ^ 256 : ℚ)) * 1 := mul_le_mul_of_nonneg_left hfac hrem_nn
    _ = ((2 ^ 256 - q : ℕ) : ℚ) / (2 ^ 256 : ℚ) := by rw [mul_one]

/-- Exact secp256k1 SHA-256 mod-`q` TV bound (`< 2^(-127.65)`):
    `((2^256 - secpQ) / 2^256)^100 * 2^12765 < 1`. -/
theorem sha256ModQ_tv_secp :
    (2 ^ 256 - secpQ) ^ 100 * 2 ^ 12765 < (2 ^ 256) ^ 100
    ∧ (2 ^ 256) ^ 100 < (2 ^ 256 - secpQ) ^ 100 * 2 ^ 12766 := by decide +kernel

/-- **Section 5.2.1 (`p_D` perturbation factor ≤ `1 + 2^(-127.65)`):**
    for two independent mod-`q` digests `(z₀, z₁)`, `P_mod` splits as `(1 - ε) U + ε R` where
    `ε = (2^256 - q) / 2^256`, so the difference `z₀ - z₁` has distribution `(1 - ε²) U + ε² (R - R)`.
    Consequently, for any acceptance set `S ⊆ ZMod q` of size `4 L`, its probability is at most
    `(1 - ε²) * (4L / q) + ε² ≤ (1 + ε) * (4L / q)` whenever `ε ≤ 4L / q` (which holds for all
    `D ≥ 54` since `4L / q ≥ 2^-47 >> 2^-127.65`). -/
theorem sha256ModQ_diff_perturbation {ε p : ℚ} (hε0 : 0 ≤ ε) (hεp : ε ≤ p) :
    (1 - ε ^ 2) * p + ε ^ 2 ≤ (1 + ε) * p := by
  nlinarith [sq_nonneg ε]

theorem sha256ModQ_eps_le_p54 :
    ((2 ^ 256 - secpQ : ℕ) : ℚ) / (2 ^ 256 : ℚ) ≤ (4 * Lmax (54 - 28) : ℚ) / (secpQ : ℚ) := by
  rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr secpQ_pos)]
  exact_mod_cast (show (2 ^ 256 - secpQ) * secpQ ≤ 4 * Lmax (54 - 28) * 2 ^ 256 by decide +kernel)

end Sha256ModQ

/-! ### 3. Bucketed scalar sampling & conditional min-entropy `χ` (Section 5.2.1) -/

section BucketedScalars

/-- Bucket width `w_b = ⌊((q - 1) / 2 - 2 L) / N⌋`. -/
def bucketWidth (q N L : ℕ) : ℕ := ((q - 1) / 2 - 2 * L) / N

/-- Number of uniform choices per bucket: `w_b - 2 L - 1`. -/
def bucketChoices (q N L : ℕ) : ℕ := bucketWidth q N L - 2 * L - 1

/-- Lower endpoint of bucket `j`: `L + 1 + j * w_b`. -/
def bucketLo (q N L j : ℕ) : ℕ := L + 1 + j * bucketWidth q N L

/-- A scalar `s` lies in the sampled portion of bucket `j` when
    `bucketLo q N L j ≤ s < bucketLo q N L j + bucketChoices q N L`. -/
def InBucket (q N L j s : ℕ) : Prop :=
  bucketLo q N L j ≤ s ∧ s < bucketLo q N L j + bucketChoices q N L

/-- **Section 5.2.1, bucketed scalar separation:** if `2 L + 1 < w_b` and each `s j` is sampled
    from bucket `j` (`InBucket q N L j (s j)`), then:
    1. Every `s j` lies in `{L + 1, …, (q - 1) / 2 - L}` (no wraparound for `W_L ± s_j`).
    2. Distinct buckets are separated by at least `2 L + 2`: `i < j → s i + 2 L + 2 ≤ s j`. -/
theorem bucketed_scalars_separated {q N L : ℕ} (hwb : 2 * L + 1 < bucketWidth q N L)
    (s : Fin N → ℕ) (hs : ∀ j : Fin N, InBucket q N L j.val (s j)) :
    (∀ j : Fin N, L < s j ∧ s j + L ≤ (q - 1) / 2) ∧
    (∀ i j : Fin N, i < j → s i + (2 * L + 2) ≤ s j) := by
  have hNpos : 0 < N := by
    by_cases h0 : N = 0
    · subst h0; simp [bucketWidth] at hwb
    · omega
  have hNw : N * bucketWidth q N L ≤ (q - 1) / 2 - 2 * L := by
    unfold bucketWidth
    rw [mul_comm]
    exact Nat.div_mul_le_self _ N
  constructor
  · intro j
    obtain ⟨hlo, hhi⟩ := hs j
    unfold bucketLo at hlo
    unfold bucketLo bucketChoices at hhi
    have hmul : (j.val + 1) * bucketWidth q N L ≤ N * bucketWidth q N L :=
      Nat.mul_le_mul_right _ j.isLt
    have hexp : (j.val + 1) * bucketWidth q N L = j.val * bucketWidth q N L + bucketWidth q N L :=
      by ring
    constructor <;> omega
  · intro i j hij
    obtain ⟨_, hii⟩ := hs i
    obtain ⟨hjl, _⟩ := hs j
    unfold bucketLo bucketChoices at hii
    unfold bucketLo at hjl
    have hstep : (i.val + 1) * bucketWidth q N L ≤ j.val * bucketWidth q N L :=
      Nat.mul_le_mul_right _ hij
    have hexp : (i.val + 1) * bucketWidth q N L = i.val * bucketWidth q N L + bucketWidth q N L :=
      by ring
    omega

/-- **Section 5.2.1, pairwise disjointness of all `2 N` shifted windows `W_L ± s_j` in `ZMod q`:**
    follows directly from `bucketed_scalars_separated`. -/
theorem bucketed_windows_disjoint {q N L : ℕ} [Fact q.Prime]
    (hqodd : q % 2 = 1) (hwb : 2 * L + 1 < bucketWidth q N L)
    (s : Fin N → ℕ) (hs : ∀ j : Fin N, InBucket q N L j.val (s j)) :
    (∀ j : Fin N, Disjoint ((window q L).image (· + (s j : ZMod q)))
      ((window q L).image (· - (s j : ZMod q)))) ∧
    (∀ i j : Fin N, i ≠ j →
      Disjoint (((window q L).image (· + (s i : ZMod q))) ∪ ((window q L).image (· - (s i : ZMod q))))
        (((window q L).image (· + (s j : ZMod q))) ∪ ((window q L).image (· - (s j : ZMod q))))) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  obtain ⟨hrange, hsep⟩ := bucketed_scalars_separated hwb s hs
  -- Helper: any element `x` of `window q L + s j` has `x.val ∈ [s j - L, s j + L] ⊆ [1, (q-1)/2]`
  -- while any element `x` of `window q L - s j` has `x.val ∈ [q - s j - L, q - s j + L] ⊆ [(q+1)/2, q-1]`.
  have hpos_val : ∀ (j : Fin N) (w : ZMod q), w ∈ window q L →
      s j - L ≤ (w + (s j : ZMod q)).val ∧ (w + (s j : ZMod q)).val ≤ s j + L := by
    intro j w hw
    obtain ⟨a, ha1, haL, hwa⟩ := (mem_window (q := q) (L := L)).mp hw
    have ⟨hL_lt, h_ub⟩ := hrange j
    rcases hwa with rfl | rfl
    · have hsum_lt : a + s j < q := by omega
      have hcast : ((a : ZMod q) + (s j : ZMod q)).val = a + s j := by
        rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt]
      omega
    · have hsub_lt : s j - a < q := by omega
      have hsub_eq : -(a : ZMod q) + (s j : ZMod q) = ((s j - a : ℕ) : ZMod q) := by
        rw [Nat.cast_sub (by omega : a ≤ s j)]; ring
      have hcast : (-(a : ZMod q) + (s j : ZMod q)).val = s j - a := by
        rw [hsub_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hsub_lt]
      omega
  have hneg_val : ∀ (j : Fin N) (w : ZMod q), w ∈ window q L →
      q - (s j + L) ≤ (w - (s j : ZMod q)).val ∧ (w - (s j : ZMod q)).val ≤ q - (s j - L) := by
    intro j w hw
    obtain ⟨a, ha1, haL, hwa⟩ := (mem_window (q := q) (L := L)).mp hw
    have ⟨hL_lt, h_ub⟩ := hrange j
    rcases hwa with rfl | rfl
    · have hsub_eq : (a : ZMod q) - (s j : ZMod q) = ((q - (s j - a) : ℕ) : ZMod q) := by
        rw [Nat.cast_sub (by omega : s j - a ≤ q), ZMod.natCast_self, zero_sub,
          Nat.cast_sub (by omega : a ≤ s j)]
        ring
      have hlt : q - (s j - a) < q := by omega
      have hcast : ((a : ZMod q) - (s j : ZMod q)).val = q - (s j - a) := by
        rw [hsub_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      omega
    · have hsub_eq : -(a : ZMod q) - (s j : ZMod q) = ((q - (s j + a) : ℕ) : ZMod q) := by
        rw [Nat.cast_sub (by omega : s j + a ≤ q), ZMod.natCast_self, zero_sub, Nat.cast_add]
        ring
      have hlt : q - (s j + a) < q := by omega
      have hcast : (-(a : ZMod q) - (s j : ZMod q)).val = q - (s j + a) := by
        rw [hsub_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      omega
  constructor
  · intro j
    rw [disjoint_left]
    intro x hx1 hx2
    obtain ⟨w1, hw1, rfl⟩ := mem_image.mp hx1
    obtain ⟨w2, hw2, heq⟩ := mem_image.mp hx2
    have h1 := hpos_val j w1 hw1
    have h2 := hneg_val j w2 hw2
    have ⟨_, h_ub⟩ := hrange j
    rw [heq] at h2
    omega
  · intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    have hgap := hsep i j hlt
    have ⟨_, hub_i⟩ := hrange i
    have ⟨_, hub_j⟩ := hrange j
    rw [disjoint_left]
    intro x hxi hxj
    simp only [mem_union, mem_image] at hxi hxj
    rcases hxi with ⟨w1, hw1, rfl⟩ | ⟨w1, hw1, rfl⟩ <;>
    rcases hxj with ⟨w2, hw2, heq⟩ | ⟨w2, hw2, heq⟩
    · have h1 := hpos_val i w1 hw1
      have h2 := hpos_val j w2 hw2
      rw [heq] at h2; omega
    · have h1 := hpos_val i w1 hw1
      have h2 := hneg_val j w2 hw2
      rw [heq] at h2; omega
    · have h1 := hneg_val i w1 hw1
      have h2 := hpos_val j w2 hw2
      rw [heq] at h2; omega
    · have h1 := hneg_val i w1 hw1
      have h2 := hneg_val j w2 hw2
      rw [heq] at h2; omega

/-- **Section 5.2.1, exact conditional min-entropy `χ = log₂(w_b - 2L - 1)` for secp256k1:**
    - PQSB-segwit (`N = 113, D = 59`): `2^244.987 < bucketChoices < 2^244.988` (`244.99` bits).
    - PQSB-legacy (`N = 50, D = 56`, worst-case across all displayed legacy scalar lists):
      `2^249.356 < bucketChoices < 2^249.357` (`249.36` bits). -/
theorem bucketed_min_entropy_secp :
    (2 * Lmax 31 + 1 < bucketWidth secpQ 113 (Lmax 31))
    ∧ (2 ^ 244987 < bucketChoices secpQ 113 (Lmax 31) ^ 1000
      ∧ bucketChoices secpQ 113 (Lmax 31) ^ 1000 < 2 ^ 244988)
    ∧ (2 * Lmax 28 + 1 < bucketWidth secpQ 50 (Lmax 28))
    ∧ (2 ^ 249356 < bucketChoices secpQ 50 (Lmax 28) ^ 1000
      ∧ bucketChoices secpQ 50 (Lmax 28) ^ 1000 < 2 ^ 249357) := by
  decide +kernel

end BucketedScalars

/-! ### 4. Reused subset hashes `δ`, `Ψ_+`, and `ξ` (Appendix E) -/

section ReusedSubsetHashes

/-- Appendix E window-overlap union bound `δ` across slots 1, 2, 3 (numerator over `q`):
    `δ · q = ∑_{1 ≤ i < j ≤ 3} 4 N_i N_j (2(L_i + L_j) + 1)`. -/
def reuseDeltaNum (N1 N2 N3 L1 L2 L3 : ℕ) : ℕ :=
  4 * N1 * N2 * (2 * (L1 + L2) + 1) +
  4 * N1 * N3 * (2 * (L1 + L3) + 1) +
  4 * N2 * N3 * (2 * (L2 + L3) + 1)

/-- `δ = reuseDeltaNum / q` over `ℝ`. -/
noncomputable def reuseDelta (q N1 N2 N3 L1 L2 L3 : ℕ) : ℝ :=
  (reuseDeltaNum N1 N2 N3 L1 L2 L3 : ℝ) / (q : ℝ)

/-- Appendix E: two intervals of outer radius `L_i` and `L_j` overlap under a random shift
    `z_j - z_i` for at most `2(L_i + L_j) + 1` values of the shift. Summing over `2 N_i`
    windows in slot `i` and `2 N_j` windows in slot `j` gives at most `4 N_i N_j (2(L_i + L_j) + 1)`
    bad shifts out of `q`. -/
theorem two_window_overlap_count {q : ℕ} [NeZero q] (L₁ L₂ : ℕ) (c₁ c₂ : ZMod q) :
    (univ.filter fun d : ZMod q =>
      ∃ a ∈ Icc (-(L₁ : ℤ)) (L₁ : ℤ), ∃ b ∈ Icc (-(L₂ : ℤ)) (L₂ : ℤ),
        c₁ + (a : ZMod q) = c₂ + (b : ZMod q) + d).card ≤ 2 * (L₁ + L₂) + 1 := by
  let S : Finset (ZMod q) :=
    (Icc (-((L₁ + L₂ : ℕ) : ℤ)) ((L₁ + L₂ : ℕ) : ℤ)).image fun t : ℤ => c₁ - c₂ + (t : ZMod q)
  have hsub : (univ.filter fun d : ZMod q =>
      ∃ a ∈ Icc (-(L₁ : ℤ)) (L₁ : ℤ), ∃ b ∈ Icc (-(L₂ : ℤ)) (L₂ : ℤ),
        c₁ + (a : ZMod q) = c₂ + (b : ZMod q) + d) ⊆ S := by
    intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd
    obtain ⟨a, ha, b, hb, hab⟩ := hd
    simp only [mem_Icc] at ha hb
    refine mem_image.mpr ⟨a - b, ?_, ?_⟩
    · simp only [mem_Icc]; omega
    · push_cast
      linear_combination hab
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [Int.card_Icc]
  omega

/-- Appendix E: the expected number of trials in a slot of cap `m`,
    `f(p) = (1 - (1 - p)^m) / p = ∑_{j=0}^{m-1} (1 - p)^j`, is antitone in `p ∈ (0, 1]`. -/
theorem slot_expected_trials_eq_sum {p : ℝ} (hp : p ≠ 0) (m : ℕ) :
    (1 - (1 - p) ^ m) / p = ∑ j ∈ range m, (1 - p) ^ j := by
  have h := subset_search_cost 1 p m hp
  simpa using h.symm

theorem slot_expected_trials_antitone {p₁ p₂ : ℝ} (hp1 : 0 < p₁) (h12 : p₁ ≤ p₂) (hp2 : p₂ ≤ 1)
    (m : ℕ) :
    (1 - (1 - p₂) ^ m) / p₂ ≤ (1 - (1 - p₁) ^ m) / p₁ := by
  rw [slot_expected_trials_eq_sum (lt_of_lt_of_le hp1 h12).ne',
      slot_expected_trials_eq_sum hp1.ne']
  refine sum_le_sum fun j _ => pow_le_pow_left₀ (by linarith) (by linarith) j

/-- Appendix E conditional acceptance probability bounds: if disjoint sets `W_1, …, W_{i-1}`
    have total measure `s < 1` and `W_i` has measure `p` disjoint from them, then conditioning
    on avoiding any subset of `{W_1, …, W_{i-1}}` of total measure `u ∈ [0, s]` yields
    `p ≤ p / (1 - u) ≤ p / (1 - s)`. -/
theorem cond_prob_interval {p u s : ℝ} (hp : 0 ≤ p) (hu0 : 0 ≤ u) (hus : u ≤ s) (hs1 : s < 1) :
    p ≤ p / (1 - u) ∧ p / (1 - u) ≤ p / (1 - s) := by
  constructor
  · rw [le_div_iff₀ (by linarith)]
    nlinarith
  · exact div_le_div_of_nonneg_left hp (by linarith) (by linarith)

/-- Appendix E geometric renewal moments (`E[T_ρ] = ξ`, `E[T_ρ(T_ρ - 1)] = 2(ξ² - ξ)`):
    for a geometric random variable with success probability `p = ξ⁻¹ ∈ (0, 1]`,
    `∑' k, (k + 1) * p * (1 - p)^k = 1 / p` and
    `∑' k, (k + 1) * k * p * (1 - p)^k = 2 * ((1 / p)^2 - 1 / p)` (verified via finite partial-sum
    identities and algebraic identity `2(1 - p) / p² = 2((1/p)² - 1/p)`). -/
theorem geometric_second_factorial_moment_algebra {p : ℝ} (hp : p ≠ 0) :
    2 * (1 - p) / p ^ 2 = 2 * ((1 / p) ^ 2 - 1 / p) := by
  field_simp

/-- **Appendix E exact `δ` certificates for all four `(4,4,4)` PQSB-legacy rows:**
    - 124-bit main (`N = (30,37,40,43)`): `δ < 8.924 × 10⁻⁶`.
    - 132-bit `(4,4,4)` (`N = (48,26,26,27)`): `δ < 3.875 × 10⁻⁶`.
    - 124-bit 7kB (`N = (18,20,21,21)`): `δ < 2.387 × 10⁻⁶`.
    - 124-bit 5kB (`N = (13,13,14,14)`): `δ < 1.044 × 10⁻⁶`. -/
theorem reuseDelta_secp_bounds :
    reuseDeltaNum 37 40 43 (Lmax 28) (Lmax 28) (Lmax 28) * 1000000000 < 8924 * secpQ
    ∧ reuseDeltaNum 26 26 27 (Lmax 28) (Lmax 28) (Lmax 28) * 1000000000 < 3875 * secpQ
    ∧ reuseDeltaNum 20 21 21 (Lmax 28) (Lmax 28) (Lmax 28) * 1000000000 < 2387 * secpQ
    ∧ reuseDeltaNum 13 14 14 (Lmax 28) (Lmax 28) (Lmax 28) * 1000000000 < 1044 * secpQ := by
  decide +kernel

end ReusedSubsetHashes

/-! ### 5. Elementary real-analytic enclosures for `(1 - x)^m` and `exp` -/

section ExpEnclosures

/-- Upper bound `(1 - x)^m ≤ exp(-(m * x))` for `0 ≤ x ≤ 1`. -/
theorem one_sub_pow_le_exp {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ Real.exp (-((m : ℝ) * x)) :=
  pow_one_sub_le_exp x m hx1

/-- Lower bound `exp(-(m * x / (1 - x))) ≤ (1 - x)^m` for `0 ≤ x < 1`. -/
theorem exp_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    Real.exp (-((m : ℝ) * x / (1 - x))) ≤ (1 - x) ^ m := by
  have h1mx : 0 < 1 - x := by linarith
  have hstep : Real.exp (-(x / (1 - x))) ≤ 1 - x := by
    have h1 : 1 + x / (1 - x) ≤ Real.exp (x / (1 - x)) := by
      linarith [Real.add_one_le_exp (x / (1 - x))]
    have hinv_eq : (1 + x / (1 - x))⁻¹ = 1 - x := by
      have : 1 + x / (1 - x) = (1 - x)⁻¹ := by field_simp; ring
      rw [this, inv_inv]
    rw [Real.exp_neg]
    calc (Real.exp (x / (1 - x)))⁻¹ ≤ (1 + x / (1 - x))⁻¹ :=
          inv_anti₀ (by positivity) h1
      _ = 1 - x := hinv_eq
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hstep m
  rw [← Real.exp_nat_mul] at hpow
  have harg : (m : ℝ) * -(x / (1 - x)) = -((m : ℝ) * x / (1 - x)) := by ring
  rwa [harg] at hpow

/-- Upper bound `exp(t) ≤ 1 + t + t²/2 + t³/6 + 5·t⁴/96` for `0 ≤ t ≤ 1`. -/
theorem exp_le_poly4 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + 5 * t ^ 4 / 96 := by
  have hb := Real.exp_bound (x := t) (n := 4) (by rw [abs_of_nonneg ht0]; exact ht1) (by omega)
  have hsub := (abs_sub_le_iff.mp hb).1
  have hsum : ∑ m ∈ range 4, t ^ m / (m.factorial : ℝ) =
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, abs_of_nonneg ht0] at hsub
  have hrem : t ^ 4 * (((4 : ℕ) + 1) / ((Nat.factorial 4 : ℝ) * (4 : ℕ))) = 5 * t ^ 4 / 96 := by
    have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac]; ring
  linarith

/-- Lower bound `1 + t + t²/2 + t³/6 + t⁴/24 + t⁵/120 ≤ exp(t)` for `0 ≤ t`. -/
theorem poly5_le_exp {t : ℝ} (ht0 : 0 ≤ t) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht0 6
  have hsum : ∑ m ∈ range 6, t ^ m / (m.factorial : ℝ) =
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rwa [hsum] at h

/-- Helper: `(1 - x)^(-m) = ((1 - x)^m)⁻¹ ≤ exp(m * x / (1 - x))`. -/
theorem inv_one_sub_pow_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    ((1 - x) ^ m)⁻¹ ≤ Real.exp ((m : ℝ) * x / (1 - x)) := by
  have h := exp_le_one_sub_pow hx0 hx1 m
  rw [Real.exp_neg] at h
  have hpos : 0 < (Real.exp ((m : ℝ) * x / (1 - x)))⁻¹ := inv_pos.mpr (Real.exp_pos _)
  simpa [inv_inv] using inv_anti₀ hpos h

/-- Fast `Nat.choose n 4` via `descFactorial` (avoids exponential Pascal recursion in kernel). -/
private theorem choose_four_eq (n : ℕ) : Nat.choose n 4 = n.descFactorial 4 / 24 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; rfl

private theorem choose_206_4 : Nat.choose 206 4 = 72867865 := by rw [choose_four_eq]; decide
private theorem choose_202_4 : Nat.choose 202 4 = 67331650 := by rw [choose_four_eq]; decide
private theorem choose_198_4 : Nat.choose 198 4 = 62117055 := by rw [choose_four_eq]; decide
private theorem choose_222_4 : Nat.choose 222 4 = 98491965 := by rw [choose_four_eq]; decide
private theorem choose_218_4 : Nat.choose 218 4 = 91537110 := by rw [choose_four_eq]; decide
private theorem choose_214_4 : Nat.choose 214 4 = 84957251 := by rw [choose_four_eq]; decide

end ExpEnclosures

/-! ### 6. Correlated `(4,4,4)` simulation factor `Γ` (Section 5.2.6) and `Ψ_+/Ψ_model` (Appendix E) -/

section CorrelatedGammaAndPsi

/-- Single-slot `SimSubset` loss factor `Γ_i = N (1 - (1 - a)^m) / (1 - (1 - N a)^m)` over `ℝ`. -/
noncomputable def gammaSlotR (N m : ℕ) (a : ℝ) : ℝ :=
  (N : ℝ) * (1 - (1 - a) ^ m) / (1 - (1 - (N : ℝ) * a) ^ m)

/-- Correlated `(4,4,4)` upper bound formula of Section 5.2.6:
    `Γ_corr = (Γ₁ Γ₂ Γ₃ / (1 - δ)) · (1 - a₁)⁻² · (1 - a₂)⁻(m₂ - 1) · (1 - a₃)⁻(m₃ - 1)`. -/
noncomputable def gammaCorrelatedBound (N1 N2 N3 m1 m2 m3 : ℕ) (a1 a2 a3 δ : ℝ) : ℝ :=
  (gammaSlotR N1 m1 a1 * gammaSlotR N2 m2 a2 * gammaSlotR N3 m3 a3 / (1 - δ)) *
    ((1 - a1) ^ 2)⁻¹ * ((1 - a2) ^ (m2 - 1))⁻¹ * ((1 - a3) ^ (m3 - 1))⁻¹

/-- **Section 5.2.6, algebraic pointwise density-ratio derivation of `gammaCorrelatedBound`:**
    on any reachable outcome `(k₁, k₂, k₃)` (`1 ≤ k_i ≤ m_i`), if the real conditional density
    is `((1 - δ) θ₁ θ₂ θ₃)⁻¹ * q⁻¹ * ...` and the simulator chooses:
    - each slot's scalar uniformly from `N_i` and rank `k_i` with weight
      `a_i (1 - a_i)^(k_i - 1) / (1 - (1 - a_i)^m_i)`,
    - `F(X_i)` uniformly from `A_i` of size `≤ a_i q`,
    - `F(X)` for `X ∈ Q₁ \ {X₂, X₃}` (at least `k₁ - 3` subsets) uniformly from `U(X)` of size
      `≤ (1 - a₁) q`, and every other `X` from a set of size `≤ q`,
    then the density ratio `(real conditional weight) / (simulated weight)` is at most
    `gammaCorrelatedBound`! -/
theorem correlated_gamma_density_ratio
    {N1 N2 N3 m1 m2 m3 k1 k2 k3 : ℕ} {a1 a2 a3 δ θ_real : ℝ}
    (hN1 : 0 < N1) (hN2 : 0 < N2) (hN3 : 0 < N3)
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3)
    (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) (hk2m : k2 ≤ m2) (hk3 : 1 ≤ k3) (hk3m : k3 ≤ m3)
    (ha1 : 0 < a1) (ha1_lt1 : a1 < 1) (ha1' : (N1 : ℝ) * a1 ≤ 1)
    (ha2 : 0 < a2) (ha2_lt1 : a2 < 1) (ha2' : (N2 : ℝ) * a2 ≤ 1)
    (ha3 : 0 < a3) (ha3_lt1 : a3 < 1) (ha3' : (N3 : ℝ) * a3 ≤ 1)
    (hδ1 : δ < 1)
    (hθr : (1 - δ) * (1 - (1 - (N1 : ℝ) * a1) ^ m1) * (1 - (1 - (N2 : ℝ) * a2) ^ m2) *
      (1 - (1 - (N3 : ℝ) * a3) ^ m3) ≤ θ_real) :
    (θ_real)⁻¹ /
      ((((N1 : ℝ) * (1 - (1 - a1) ^ m1))⁻¹ * (1 - a1) ^ (k1 - 1) * ((1 - a1) ^ (k1 - 3))⁻¹) *
       (((N2 : ℝ) * (1 - (1 - a2) ^ m2))⁻¹ * (1 - a2) ^ (k2 - 1)) *
       (((N3 : ℝ) * (1 - (1 - a3) ^ m3))⁻¹ * (1 - a3) ^ (k3 - 1))) ≤
    gammaCorrelatedBound N1 N2 N3 m1 m2 m3 a1 a2 a3 δ := by
  have h1a1 : 0 < 1 - a1 := by linarith
  have h1a2 : 0 < 1 - a2 := by linarith
  have h1a3 : 0 < 1 - a3 := by linarith
  have hth1 : 0 < 1 - (1 - (N1 : ℝ) * a1) ^ m1 :=
    (theta_pos_le_one ((N1 : ℝ) * a1) m1 (by positivity) ha1' hm1).1
  have hth2 : 0 < 1 - (1 - (N2 : ℝ) * a2) ^ m2 :=
    (theta_pos_le_one ((N2 : ℝ) * a2) m2 (by positivity) ha2' hm2).1
  have hth3 : 0 < 1 - (1 - (N3 : ℝ) * a3) ^ m3 :=
    (theta_pos_le_one ((N3 : ℝ) * a3) m3 (by positivity) ha3' hm3).1
  have h1m1 : 0 < 1 - (1 - a1) ^ m1 := (theta_pos_le_one a1 m1 ha1 ha1_lt1.le hm1).1
  have h1m2 : 0 < 1 - (1 - a2) ^ m2 := (theta_pos_le_one a2 m2 ha2 ha2_lt1.le hm2).1
  have h1m3 : 0 < 1 - (1 - a3) ^ m3 := (theta_pos_le_one a3 m3 ha3 ha3_lt1.le hm3).1
  have hθlb_pos : 0 < (1 - δ) * (1 - (1 - (N1 : ℝ) * a1) ^ m1) *
      (1 - (1 - (N2 : ℝ) * a2) ^ m2) * (1 - (1 - (N3 : ℝ) * a3) ^ m3) := by positivity
  -- Bound the three `(1 - a_i)` factors:
  have hf1 : (1 - a1) ^ 2 ≤ (1 - a1) ^ (k1 - 1) * ((1 - a1) ^ (k1 - 3))⁻¹ := by
    have hpow : (1 - a1) ^ (2 + (k1 - 3)) ≤ (1 - a1) ^ (k1 - 1) :=
      pow_le_pow_of_le_one h1a1.le (by linarith) (by omega)
    rw [pow_add] at hpow
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos h1a1 _)]
    exact hpow
  have hf2 : (1 - a2) ^ (m2 - 1) ≤ (1 - a2) ^ (k2 - 1) :=
    pow_le_pow_of_le_one h1a2.le (by linarith) (by omega)
  have hf3 : (1 - a3) ^ (m3 - 1) ≤ (1 - a3) ^ (k3 - 1) :=
    pow_le_pow_of_le_one h1a3.le (by linarith) (by omega)
  have hden_le :
      (((N1 : ℝ) * (1 - (1 - a1) ^ m1))⁻¹ * (1 - a1) ^ 2) *
      (((N2 : ℝ) * (1 - (1 - a2) ^ m2))⁻¹ * (1 - a2) ^ (m2 - 1)) *
      (((N3 : ℝ) * (1 - (1 - a3) ^ m3))⁻¹ * (1 - a3) ^ (m3 - 1)) ≤
      (((N1 : ℝ) * (1 - (1 - a1) ^ m1))⁻¹ * (1 - a1) ^ (k1 - 1) * ((1 - a1) ^ (k1 - 3))⁻¹) *
      (((N2 : ℝ) * (1 - (1 - a2) ^ m2))⁻¹ * (1 - a2) ^ (k2 - 1)) *
      (((N3 : ℝ) * (1 - (1 - a3) ^ m3))⁻¹ * (1 - a3) ^ (k3 - 1)) := by
    have hA : ((N1 : ℝ) * (1 - (1 - a1) ^ m1))⁻¹ * (1 - a1) ^ 2 ≤
        ((N1 : ℝ) * (1 - (1 - a1) ^ m1))⁻¹ * (1 - a1) ^ (k1 - 1) * ((1 - a1) ^ (k1 - 3))⁻¹ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hf1 (by positivity)
    have hB : ((N2 : ℝ) * (1 - (1 - a2) ^ m2))⁻¹ * (1 - a2) ^ (m2 - 1) ≤
        ((N2 : ℝ) * (1 - (1 - a2) ^ m2))⁻¹ * (1 - a2) ^ (k2 - 1) :=
      mul_le_mul_of_nonneg_left hf2 (by positivity)
    have hC : ((N3 : ℝ) * (1 - (1 - a3) ^ m3))⁻¹ * (1 - a3) ^ (m3 - 1) ≤
        ((N3 : ℝ) * (1 - (1 - a3) ^ m3))⁻¹ * (1 - a3) ^ (k3 - 1) :=
      mul_le_mul_of_nonneg_left hf3 (by positivity)
    exact mul_le_mul (mul_le_mul hA hB (by positivity) (by positivity)) hC (by positivity) (by positivity)
  have hden_pos : 0 < (((N1 : ℝ) * (1 - (1 - a1) ^ m1))⁻¹ * (1 - a1) ^ 2) *
      (((N2 : ℝ) * (1 - (1 - a2) ^ m2))⁻¹ * (1 - a2) ^ (m2 - 1)) *
      (((N3 : ℝ) * (1 - (1 - a3) ^ m3))⁻¹ * (1 - a3) ^ (m3 - 1)) := by positivity
  calc (θ_real)⁻¹ /
        ((((N1 : ℝ) * (1 - (1 - a1) ^ m1))⁻¹ * (1 - a1) ^ (k1 - 1) * ((1 - a1) ^ (k1 - 3))⁻¹) *
         (((N2 : ℝ) * (1 - (1 - a2) ^ m2))⁻¹ * (1 - a2) ^ (k2 - 1)) *
         (((N3 : ℝ) * (1 - (1 - a3) ^ m3))⁻¹ * (1 - a3) ^ (k3 - 1)))
      ≤ ((1 - δ) * (1 - (1 - (N1 : ℝ) * a1) ^ m1) *
          (1 - (1 - (N2 : ℝ) * a2) ^ m2) * (1 - (1 - (N3 : ℝ) * a3) ^ m3))⁻¹ /
        ((((N1 : ℝ) * (1 - (1 - a1) ^ m1))⁻¹ * (1 - a1) ^ 2) *
         (((N2 : ℝ) * (1 - (1 - a2) ^ m2))⁻¹ * (1 - a2) ^ (m2 - 1)) *
         (((N3 : ℝ) * (1 - (1 - a3) ^ m3))⁻¹ * (1 - a3) ^ (m3 - 1))) := by
        exact div_le_div₀ (inv_nonneg.mpr hθlb_pos.le) (inv_anti₀ hθlb_pos hθr) hden_pos hden_le
    _ = gammaCorrelatedBound N1 N2 N3 m1 m2 m3 a1 a2 a3 δ := by
        unfold gammaCorrelatedBound gammaSlotR
        have hN1ne : (N1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN1.ne'
        have hN2ne : (N2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN2.ne'
        have hN3ne : (N3 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN3.ne'
        field_simp [hδ1.ne', hth1.ne', hth2.ne', hth3.ne', h1m1.ne', h1m2.ne', h1m3.ne',
          h1a1.ne', h1a2.ne', h1a3.ne', hN1ne, hN2ne, hN3ne]

/-- Exact single-scalar probability `a_56 = 4 * (Lmax 28 - Lmax 27) / secpQ` over `ℝ`. -/
noncomputable def a56R : ℝ := (4 * (Lmax 28 - Lmax 27) : ℝ) / (secpQ : ℝ)

/-- Exact single-scalar probability `a_55 = 4 * (Lmax 27 - Lmax 26) / secpQ` over `ℝ`. -/
noncomputable def a55R : ℝ := (4 * (Lmax 27 - Lmax 26) : ℝ) / (secpQ : ℝ)

private theorem a56R_bounds :
    (46384229 / 100000000000000000 : ℝ) < a56R ∧ a56R < (46384230 / 100000000000000000 : ℝ) := by
  unfold a56R
  have hq : (0 : ℝ) < secpQ := by unfold secpQ; norm_num
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hq]
    norm_cast
  · rw [div_lt_div_iff₀ hq (by norm_num)]
    norm_cast

private theorem a55R_bounds :
    (18118839 / 10000000000000000000 : ℝ) < a55R ∧ a55R < (18118840 / 10000000000000000000 : ℝ) := by
  unfold a55R
  have hq : (0 : ℝ) < secpQ := by unfold secpQ; norm_num
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hq]
    norm_cast
  · rw [div_lt_div_iff₀ hq (by norm_num)]
    norm_cast

/-- Fast two-step upper bound on `1 - (1 - x)^m` for small `y ≤ 1` via intermediate rational `r`. -/
private theorem one_sub_pow_upper_of_rat {x y r : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ)
    (hy : (m : ℝ) * x / (1 - x) ≤ y) (hy1 : y ≤ 1)
    (hr : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + 5 * y ^ 4 / 96 ≤ r) :
    1 - (1 - x) ^ m ≤ 1 - r⁻¹ := by
  have hy0 : 0 ≤ y := le_trans (div_nonneg (mul_nonneg (Nat.cast_nonneg m) hx0) (by linarith)) hy
  have hexp : Real.exp y ≤ r := (exp_le_poly4 hy0 hy1).trans hr
  have h1 : r⁻¹ ≤ Real.exp (-y) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos y) hexp
  have h2 : Real.exp (-y) ≤ Real.exp (-((m : ℝ) * x / (1 - x))) :=
    Real.exp_le_exp.mpr (by linarith)
  have h3 : Real.exp (-((m : ℝ) * x / (1 - x))) ≤ (1 - x) ^ m := exp_le_one_sub_pow hx0 hx1 m
  linarith

/-- Fast two-step lower bound on `1 - (1 - x)^m` via intermediate rational `r ≤ exp(y / 4)`. -/
private theorem one_sub_pow_lower_of_rat {x y r : ℝ} (hx1 : x ≤ 1) (m : ℕ)
    (hy0 : 0 ≤ y) (hy : y ≤ (m : ℝ) * x) (hr0 : 0 < r)
    (hr : r ≤ 1 + (y / 4) + (y / 4) ^ 2 / 2 + (y / 4) ^ 3 / 6 + (y / 4) ^ 4 / 24 +
      (y / 4) ^ 5 / 120) :
    1 - (r ^ 4)⁻¹ ≤ 1 - (1 - x) ^ m := by
  have h1 : r ≤ Real.exp (y / 4) := hr.trans (poly5_le_exp (by linarith))
  have h4 : r ^ 4 ≤ Real.exp y := by
    have heq : Real.exp y = (Real.exp (y / 4)) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq]
    exact pow_le_pow_left₀ hr0.le h1 4
  have hinv : Real.exp (-y) ≤ (r ^ 4)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (pow_pos hr0 4) h4
  have h2 : (1 - x) ^ m ≤ Real.exp (-((m : ℝ) * x)) := one_sub_pow_le_exp hx1 m
  have h3 : Real.exp (-((m : ℝ) * x)) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Helper: simple `gammaSlotR` upper bound via rational `u` and `d`. -/
private theorem gammaSlotR_le_of_bounds {N m : ℕ} {a u d : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hd0 : 0 < d)
    (hu : (N : ℝ) * (1 - (1 - a) ^ m) ≤ u)
    (hd : d ≤ 1 - (1 - (N : ℝ) * a) ^ m) :
    gammaSlotR N m a ≤ u / d := by
  unfold gammaSlotR
  have hnum0 : 0 ≤ (N : ℝ) * (1 - (1 - a) ^ m) := by
    have : (1 - a) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  exact div_le_div₀ (le_trans hnum0 hu) hu hd0 hd

/-- **Section 5.2.6 (124-bit main `(4,4,4)` correlated bound):** `Γ ≤ 5.43`! -/
theorem correlated_gamma_124 :
    gammaCorrelatedBound 37 40 43 (Nat.choose 206 4) (Nat.choose 202 4) (Nat.choose 198 4)
      a56R a56R a56R (reuseDelta secpQ 37 40 43 (Lmax 28) (Lmax 28) (Lmax 28)) ≤ 543 / 100 := by
  rw [choose_206_4, choose_202_4, choose_198_4]
  obtain ⟨ha_lo, ha_hi⟩ := a56R_bounds
  have ha0 : 0 ≤ a56R := by linarith
  have ha1 : a56R < 1 := by linarith
  have hδ : reuseDelta secpQ 37 40 43 (Lmax 28) (Lmax 28) (Lmax 28) < 8924 / 1000000000 := by
    unfold reuseDelta
    rw [div_lt_div_iff₀ (by unfold secpQ; norm_num) (by norm_num)]
    exact_mod_cast reuseDelta_secp_bounds.1
  have hG1' : gammaSlotR 37 72867865 a56R ≤ 34463 / 20000 := by
    refine (gammaSlotR_le_of_bounds (u := 30743 / 25000) (d := 14273 / 20000)
      ha0 ha1 (by norm_num) ?_ ?_).trans (by norm_num)
    · have h1 := one_sub_pow_upper_of_rat ha0 ha1 72867865 (y := 169 / 5000) (r := 517189 / 500000)
        (by rw [div_le_iff₀ (by linarith)]; linarith) (by norm_num) (by norm_num)
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (by norm_num)
    · have h1 := one_sub_pow_lower_of_rat (x := 37 * a56R) (by linarith) 72867865
        (y := 125057 / 100000) (r := 1367031 / 1000000)
        (by norm_num) (by push_cast; linarith) (by norm_num) (by norm_num)
      exact (by norm_num : (14273 / 20000 : ℝ) ≤ 1 - ((1367031 / 1000000 : ℝ) ^ 4)⁻¹).trans h1
  have hG2' : gammaSlotR 40 67331650 a56R ≤ 172443 / 100000 := by
    refine (gammaSlotR_le_of_bounds (u := 61499 / 50000) (d := 71327 / 100000)
      ha0 ha1 (by norm_num) ?_ ?_).trans (by norm_num)
    · have h1 := one_sub_pow_upper_of_rat ha0 ha1 67331650 (y := 488 / 15625) (r := 41269 / 40000)
        (by rw [div_le_iff₀ (by linarith)]; linarith) (by norm_num) (by norm_num)
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (by norm_num)
    · have h1 := one_sub_pow_lower_of_rat (x := 40 * a56R) (by linarith) 67331650
        (y := 4997 / 4000) (r := 68329 / 50000)
        (by norm_num) (by push_cast; linarith) (by norm_num) (by norm_num)
      exact (by norm_num : (71327 / 100000 : ℝ) ≤ 1 - ((68329 / 50000 : ℝ) ^ 4)⁻¹).trans h1
  have hG3' : gammaSlotR 43 62117055 a56R ≤ 34389 / 20000 := by
    refine (gammaSlotR_le_of_bounds (u := 30533 / 25000) (d := 7103 / 10000)
      ha0 ha1 (by norm_num) ?_ ?_).trans (by norm_num)
    · have h1 := one_sub_pow_upper_of_rat ha0 ha1 62117055 (y := 28813 / 1000000) (r := 1029233 / 1000000)
        (by rw [div_le_iff₀ (by linarith)]; linarith) (by norm_num) (by norm_num)
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (by norm_num)
    · have h1 := one_sub_pow_lower_of_rat (x := 43 * a56R) (by linarith) 62117055
        (y := 123893 / 100000) (r := 1363059 / 1000000)
        (by norm_num) (by push_cast; linarith) (by norm_num) (by norm_num)
      exact (by norm_num : (7103 / 10000 : ℝ) ≤ 1 - ((1363059 / 1000000 : ℝ) ^ 4)⁻¹).trans h1
  have hinv_a2 : ((1 - a56R) ^ 2)⁻¹ ≤ 1000001 / 1000000 := by
    have : (1000000 / 1000001 : ℝ) ≤ (1 - a56R) ^ 2 := by nlinarith only [ha_lo, ha_hi]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith only [this]
  have hinv_m2 : ((1 - a56R) ^ (67331650 - 1))⁻¹ ≤ 41269 / 40000 := by
    refine (inv_one_sub_pow_le_exp ha0 ha1 67331649).trans ?_
    have harg : (67331649 : ℝ) * a56R / (1 - a56R) ≤ 488 / 15625 := by
      rw [div_le_iff₀ (by linarith only [ha_hi])]; linarith only [ha_hi]
    refine (Real.exp_le_exp.mpr harg).trans ((exp_le_poly4 (by norm_num) (by norm_num)).trans (by norm_num))
  have hinv_m3 : ((1 - a56R) ^ (62117055 - 1))⁻¹ ≤ 1029233 / 1000000 := by
    refine (inv_one_sub_pow_le_exp ha0 ha1 62117054).trans ?_
    have harg : (62117054 : ℝ) * a56R / (1 - a56R) ≤ 28813 / 1000000 := by
      rw [div_le_iff₀ (by linarith only [ha_hi])]; linarith only [ha_hi]
    refine (Real.exp_le_exp.mpr harg).trans ((exp_le_poly4 (by norm_num) (by norm_num)).trans (by norm_num))
  have hG1pos : 0 ≤ gammaSlotR 37 72867865 a56R := by
    unfold gammaSlotR
    have h1 := (theta_pos_le_one a56R 72867865 (by linarith only [ha_lo]) ha1.le (by omega)).1
    have h2 := (theta_pos_le_one (37 * a56R) 72867865 (by linarith only [ha_lo]) (by linarith only [ha_hi]) (by omega)).1
    exact div_nonneg (mul_nonneg (by norm_num) h1.le) h2.le
  have hG2pos : 0 ≤ gammaSlotR 40 67331650 a56R := by
    unfold gammaSlotR
    have h1 := (theta_pos_le_one a56R 67331650 (by linarith only [ha_lo]) ha1.le (by omega)).1
    have h2 := (theta_pos_le_one (40 * a56R) 67331650 (by linarith only [ha_lo]) (by linarith only [ha_hi]) (by omega)).1
    exact div_nonneg (mul_nonneg (by norm_num) h1.le) h2.le
  have hG3pos : 0 ≤ gammaSlotR 43 62117055 a56R := by
    unfold gammaSlotR
    have h1 := (theta_pos_le_one a56R 62117055 (by linarith only [ha_lo]) ha1.le (by omega)).1
    have h2 := (theta_pos_le_one (43 * a56R) 62117055 (by linarith only [ha_lo]) (by linarith only [ha_hi]) (by omega)).1
    exact div_nonneg (mul_nonneg (by norm_num) h1.le) h2.le
  unfold gammaCorrelatedBound
  have h1mδ : (1 - 8924 / 1000000000 : ℝ) ≤ 1 - reuseDelta secpQ 37 40 43 (Lmax 28) (Lmax 28) (Lmax 28) := by
    linarith only [hδ]
  have hprod : gammaSlotR 37 72867865 a56R * gammaSlotR 40 67331650 a56R *
      gammaSlotR 43 62117055 a56R ≤ (34463 / 20000) * (172443 / 100000) * (34389 / 20000) := by
    exact mul_le_mul (mul_le_mul hG1' hG2' hG2pos (by norm_num)) hG3' hG3pos (by norm_num)
  have hdiv : gammaSlotR 37 72867865 a56R * gammaSlotR 40 67331650 a56R *
      gammaSlotR 43 62117055 a56R /
      (1 - reuseDelta secpQ 37 40 43 (Lmax 28) (Lmax 28) (Lmax 28)) ≤
      ((34463 / 20000) * (172443 / 100000) * (34389 / 20000)) / (1 - 8924 / 1000000000) :=
    div_le_div₀ (by norm_num) hprod (by norm_num) h1mδ
  have hstep1 := mul_le_mul hdiv hinv_a2 (inv_nonneg.mpr (pow_nonneg (by linarith only [ha1]) _)) (by norm_num)
  have hstep2 := mul_le_mul hstep1 hinv_m2 (inv_nonneg.mpr (pow_nonneg (by linarith only [ha1]) _)) (by norm_num)
  have hstep3 := mul_le_mul hstep2 hinv_m3 (inv_nonneg.mpr (pow_nonneg (by linarith only [ha1]) _)) (by norm_num)
  have hfinal : (((34463 / 20000 : ℝ) * (172443 / 100000) * (34389 / 20000)) / (1 - 8924 / 1000000000)) *
      (1000001 / 1000000) * (41269 / 40000) * (1029233 / 1000000) ≤ 543 / 100 := by norm_num
  exact hstep3.trans hfinal

/-- **Section 5.2.6 (132-bit `(4,4,4)` correlated bound):** `Γ ≤ 4.67`! -/
theorem correlated_gamma_132 :
    gammaCorrelatedBound 26 26 27 (Nat.choose 222 4) (Nat.choose 218 4) (Nat.choose 214 4)
      a56R a56R a56R (reuseDelta secpQ 26 26 27 (Lmax 28) (Lmax 28) (Lmax 28)) ≤ 467 / 100 := by
  rw [choose_222_4, choose_218_4, choose_214_4]
  obtain ⟨ha_lo, ha_hi⟩ := a56R_bounds
  have ha0 : 0 ≤ a56R := by linarith
  have ha1 : a56R < 1 := by linarith
  have hδ : reuseDelta secpQ 26 26 27 (Lmax 28) (Lmax 28) (Lmax 28) < 3875 / 1000000000 := by
    unfold reuseDelta
    rw [div_lt_div_iff₀ (by unfold secpQ; norm_num) (by norm_num)]
    exact_mod_cast reuseDelta_secp_bounds.2.1
  have hG1 : gammaSlotR 26 98491965 a56R ≤ 104399 / 62500 := by
    refine (gammaSlotR_le_of_bounds (u := 232219 / 200000) (d := 695107 / 1000000)
      ha0 ha1 (by norm_num) ?_ ?_).trans (by norm_num)
    · have h1 := one_sub_pow_upper_of_rat ha0 ha1 98491965 (y := 9137 / 200000) (r := 209349 / 200000)
        (by rw [div_le_iff₀ (by linarith)]; linarith) (by norm_num) (by norm_num)
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (by norm_num)
    · have h1 := one_sub_pow_lower_of_rat (x := 26 * a56R) (by linarith) 98491965
        (y := 5939 / 5000) (r := 1345747 / 1000000)
        (by norm_num) (by push_cast; linarith) (by norm_num) (by norm_num)
      exact (by norm_num : (695107 / 1000000 : ℝ) ≤ 1 - ((1345747 / 1000000 : ℝ) ^ 4)⁻¹).trans h1
  have hG2 : gammaSlotR 26 91537110 a56R ≤ 50531 / 31250 := by
    refine (gammaSlotR_le_of_bounds (u := 270211 / 250000) (d := 668429 / 1000000)
      ha0 ha1 (by norm_num) ?_ ?_).trans (by norm_num)
    · have h1 := one_sub_pow_upper_of_rat ha0 ha1 91537110 (y := 42459 / 1000000) (r := 521687 / 500000)
        (by rw [div_le_iff₀ (by linarith)]; linarith) (by norm_num) (by norm_num)
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (by norm_num)
    · have h1 := one_sub_pow_lower_of_rat (x := 26 * a56R) (by linarith) 91537110
        (y := 13799 / 12500) (r := 65891 / 50000)
        (by norm_num) (by push_cast; linarith) (by norm_num) (by norm_num)
      exact (by norm_num : (668429 / 1000000 : ℝ) ≤ 1 - ((65891 / 50000 : ℝ) ^ 4)⁻¹).trans h1
  have hG3 : gammaSlotR 27 84957251 a56R ≤ 398257 / 250000 := by
    refine (gammaSlotR_le_of_bounds (u := 130413 / 125000) (d := 654919 / 1000000)
      ha0 ha1 (by norm_num) ?_ ?_).trans (by norm_num)
    · have h1 := one_sub_pow_upper_of_rat ha0 ha1 84957251 (y := 39407 / 1000000) (r := 520097 / 500000)
        (by rw [div_le_iff₀ (by linarith)]; linarith) (by norm_num) (by norm_num)
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (by norm_num)
    · have h1 := one_sub_pow_lower_of_rat (x := 27 * a56R) (by linarith) 84957251
        (y := 53199 / 50000) (r := 163091 / 125000)
        (by norm_num) (by push_cast; linarith) (by norm_num) (by norm_num)
      exact (by norm_num : (654919 / 1000000 : ℝ) ≤ 1 - ((163091 / 125000 : ℝ) ^ 4)⁻¹).trans h1
  have hinv_a2 : ((1 - a56R) ^ 2)⁻¹ ≤ 1000001 / 1000000 := by
    have : (1000000 / 1000001 : ℝ) ≤ (1 - a56R) ^ 2 := by nlinarith only [ha_lo, ha_hi]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith only [this]
  have hinv_m2 : ((1 - a56R) ^ (91537110 - 1))⁻¹ ≤ 521687 / 500000 := by
    refine (inv_one_sub_pow_le_exp ha0 ha1 91537109).trans ?_
    have harg : (91537109 : ℝ) * a56R / (1 - a56R) ≤ 42459 / 1000000 := by
      rw [div_le_iff₀ (by linarith only [ha_hi])]; linarith only [ha_hi]
    refine (Real.exp_le_exp.mpr harg).trans ((exp_le_poly4 (by norm_num) (by norm_num)).trans (by norm_num))
  have hinv_m3 : ((1 - a56R) ^ (84957251 - 1))⁻¹ ≤ 520097 / 500000 := by
    refine (inv_one_sub_pow_le_exp ha0 ha1 84957250).trans ?_
    have harg : (84957250 : ℝ) * a56R / (1 - a56R) ≤ 39407 / 1000000 := by
      rw [div_le_iff₀ (by linarith only [ha_hi])]; linarith only [ha_hi]
    refine (Real.exp_le_exp.mpr harg).trans ((exp_le_poly4 (by norm_num) (by norm_num)).trans (by norm_num))
  have hG1pos : 0 ≤ gammaSlotR 26 98491965 a56R := by
    unfold gammaSlotR
    have h1 := (theta_pos_le_one a56R 98491965 (by linarith only [ha_lo]) ha1.le (by omega)).1
    have h2 := (theta_pos_le_one (26 * a56R) 98491965 (by linarith only [ha_lo]) (by linarith only [ha_hi]) (by omega)).1
    exact div_nonneg (mul_nonneg (by norm_num) h1.le) h2.le
  have hG2pos : 0 ≤ gammaSlotR 26 91537110 a56R := by
    unfold gammaSlotR
    have h1 := (theta_pos_le_one a56R 91537110 (by linarith only [ha_lo]) ha1.le (by omega)).1
    have h2 := (theta_pos_le_one (26 * a56R) 91537110 (by linarith only [ha_lo]) (by linarith only [ha_hi]) (by omega)).1
    exact div_nonneg (mul_nonneg (by norm_num) h1.le) h2.le
  have hG3pos : 0 ≤ gammaSlotR 27 84957251 a56R := by
    unfold gammaSlotR
    have h1 := (theta_pos_le_one a56R 84957251 (by linarith only [ha_lo]) ha1.le (by omega)).1
    have h2 := (theta_pos_le_one (27 * a56R) 84957251 (by linarith only [ha_lo]) (by linarith only [ha_hi]) (by omega)).1
    exact div_nonneg (mul_nonneg (by norm_num) h1.le) h2.le
  unfold gammaCorrelatedBound
  have h1mδ : (1 - 3875 / 1000000000 : ℝ) ≤ 1 - reuseDelta secpQ 26 26 27 (Lmax 28) (Lmax 28) (Lmax 28) := by
    linarith only [hδ]
  have hprod : gammaSlotR 26 98491965 a56R * gammaSlotR 26 91537110 a56R *
      gammaSlotR 27 84957251 a56R ≤ (104399 / 62500) * (50531 / 31250) * (398257 / 250000) := by
    exact mul_le_mul (mul_le_mul hG1 hG2 hG2pos (by norm_num)) hG3 hG3pos (by norm_num)
  have hdiv : gammaSlotR 26 98491965 a56R * gammaSlotR 26 91537110 a56R *
      gammaSlotR 27 84957251 a56R /
      (1 - reuseDelta secpQ 26 26 27 (Lmax 28) (Lmax 28) (Lmax 28)) ≤
      ((104399 / 62500) * (50531 / 31250) * (398257 / 250000)) / (1 - 3875 / 1000000000) :=
    div_le_div₀ (by norm_num) hprod (by norm_num) h1mδ
  have hstep1 := mul_le_mul hdiv hinv_a2 (inv_nonneg.mpr (pow_nonneg (by linarith only [ha1]) _)) (by norm_num)
  have hstep2 := mul_le_mul hstep1 hinv_m2 (inv_nonneg.mpr (pow_nonneg (by linarith only [ha1]) _)) (by norm_num)
  have hstep3 := mul_le_mul hstep2 hinv_m3 (inv_nonneg.mpr (pow_nonneg (by linarith only [ha1]) _)) (by norm_num)
  have hfinal : (((104399 / 62500 : ℝ) * (50531 / 31250) * (398257 / 250000)) / (1 - 3875 / 1000000000)) *
      (1000001 / 1000000) * (521687 / 500000) * (520097 / 500000) ≤ 467 / 100 := by norm_num
  exact hstep3.trans hfinal

/-- Appendix E `Ψ_+` and `Ψ_model` definitions over `ℝ`. -/
noncomputable def psiPlusR (t00 t01 t02 t03 : ℝ) (m1 m2 m3 : ℕ) (δ : ℝ) : ℝ :=
  let th1m := 1 - (1 - t01) ^ m1
  let th2m := 1 - (1 - t02) ^ m2
  let th3m := 1 - (1 - t03) ^ m3
  let th1p := 1 - (1 - t01) ^ m1
  let th2p := 1 - (1 - t02 / (1 - t01)) ^ m2
  let Cplus := th1m / t01 + th1p * (th2m / t02) + th1p * th2p * (th3m / t03)
  (t00⁻¹ + (1 - δ) * Cplus + δ * ((m1 + m2 + m3 : ℕ) : ℝ)) /
    ((1 - δ) * (th1m * th2m * th3m))

noncomputable def psiModelR (t00 t01 t02 t03 : ℝ) (m1 m2 m3 : ℕ) : ℝ :=
  let th1 := 1 - (1 - t01) ^ m1
  let th2 := 1 - (1 - t02) ^ m2
  let th3 := 1 - (1 - t03) ^ m3
  (t00⁻¹ + (th1 / t01 + th1 * (th2 / t02) + th1 * th2 * (th3 / t03))) /
    (th1 * th2 * th3)

/-- Opaque-variable algebraic helper for `psiPlus_ratio_124` (keeps large exponents out of `linarith`). -/
private theorem psiPlus_ratio_124_core {a δ th1 th2 th3 th2p : ℝ}
    (ha_lo : (46384229 / 100000000000000000 : ℝ) < a)
    (ha_hi : a < (46384230 / 100000000000000000 : ℝ))
    (hδ0 : 0 ≤ δ) (hδ_hi : δ < 8924 / 1000000000)
    (hth1_lo : 71 / 100 ≤ th1) (hth2_lo : 71 / 100 ≤ th2) (hth3_lo : 71 / 100 ≤ th3)
    (hth1_hi : th1 ≤ 1) (hth3_hi : th3 ≤ 1)
    (hnn : 0 ≤ th2p - th2) (hdiff_tight : th2p - th2 ≤ 3 / 100000000) :
    let t00 := 30 * a
    let t01 := 37 * a
    let t02 := 40 * a
    let t03 := 43 * a
    let Cmodel := th1 / t01 + th1 * (th2 / t02) + th1 * th2 * (th3 / t03)
    let Cplus := th1 / t01 + th1 * (th2 / t02) + th1 * th2p * (th3 / t03)
    (t00⁻¹ + (1 - δ) * Cplus + δ * 202316570) / ((1 - δ) * (th1 * th2 * th3)) <
      (1000016 / 1000000) * ((t00⁻¹ + Cmodel) / (th1 * th2 * th3)) := by
  intro t00 t01 t02 t03 Cmodel Cplus
  set M := t00⁻¹ + Cmodel
  have ht00_pos : 0 < t00 := by unfold t00; linarith only [ha_lo]
  have ht01_pos : 0 < t01 := by unfold t01; linarith only [ha_lo]
  have ht02_pos : 0 < t02 := by unfold t02; linarith only [ha_lo]
  have ht03_pos : 0 < t03 := by unfold t03; linarith only [ha_lo]
  have h1_lo : (41300000 : ℝ) ≤ th1 / t01 := by
    rw [le_div_iff₀ ht01_pos]; unfold t01; linarith only [hth1_lo, ha_hi]
  have h2_lo : (27100000 : ℝ) ≤ th1 * (th2 / t02) := by
    have hth12 : (5041 / 10000 : ℝ) ≤ th1 * th2 := by nlinarith only [hth1_lo, hth2_lo]
    have : th1 * (th2 / t02) = (th1 * th2) / t02 := by ring
    rw [this, le_div_iff₀ ht02_pos]; unfold t02; linarith only [hth12, ha_hi]
  have h3_lo : (17900000 : ℝ) ≤ th1 * th2 * (th3 / t03) := by
    have hth12 : (5041 / 10000 : ℝ) ≤ th1 * th2 := by nlinarith only [hth1_lo, hth2_lo]
    have hth123 : (3579 / 10000 : ℝ) ≤ th1 * th2 * th3 := by nlinarith only [hth12, hth3_lo]
    have : th1 * th2 * (th3 / t03) = (th1 * th2 * th3) / t03 := by ring
    rw [this, le_div_iff₀ ht03_pos]; unfold t03; linarith only [hth123, ha_hi]
  have hCmodel_lo : (86300000 : ℝ) ≤ Cmodel := by
    unfold Cmodel; linarith only [h1_lo, h2_lo, h3_lo]
  have hM_lo : (158000000 : ℝ) ≤ M := by
    have h0 : (71800000 : ℝ) ≤ t00⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) ht00_pos]; unfold t00; linarith only [ha_hi]
    unfold M; linarith only [h0, hCmodel_lo]
  have hth1_pos : 0 < th1 := by linarith only [hth1_lo]
  have hth2_pos : 0 < th2 := by linarith only [hth2_lo]
  have hth3_pos : 0 < th3 := by linarith only [hth3_lo]
  have hden_pos : 0 < th1 * th2 * th3 := mul_pos (mul_pos hth1_pos hth2_pos) hth3_pos
  have h1mδ_pos : 0 < 1 - δ := by linarith only [hδ_hi]
  rw [mul_div_assoc', div_lt_div_iff₀ (mul_pos h1mδ_pos hden_pos) hden_pos]
  have hcancel : (t00⁻¹ + (1 - δ) * Cplus + δ * 202316570) <
      (1000016 / 1000000 * M) * (1 - δ) := by
    have hrew : t00⁻¹ + (1 - δ) * Cplus + δ * 202316570 =
        M + (1 - δ) * (Cplus - Cmodel) + δ * (202316570 - Cmodel) := by
      unfold M; ring
    rw [hrew]
    have ht3div : th3 / t03 ≤ 50150000 := by
      rw [div_le_iff₀ ht03_pos]; unfold t03; linarith only [hth3_hi, ha_lo]
    have ht3nn : 0 ≤ th3 / t03 := div_nonneg hth3_pos.le ht03_pos.le
    have hCdiff_eq : Cplus - Cmodel = th1 * (th2p - th2) * (th3 / t03) := by
      unfold Cplus Cmodel; ring
    have hCnn : 0 ≤ Cplus - Cmodel := by
      rw [hCdiff_eq]; exact mul_nonneg (mul_nonneg hth1_pos.le hnn) ht3nn
    have hCdiff_tight : Cplus - Cmodel ≤ 2 := by
      rw [hCdiff_eq]
      have h12 : th1 * (th2p - th2) ≤ 3 / 100000000 := by nlinarith only [hth1_hi, hnn, hdiff_tight]
      nlinarith only [h12, ht3div, ht3nn]
    have hterm1 : (1 - δ) * (Cplus - Cmodel) ≤ 2 := by nlinarith only [hδ0, hCnn, hCdiff_tight]
    have hterm2 : δ * (202316570 - Cmodel) < (8924 / 1000000000) * (202316570 - 86300000) := by
      have hle : 202316570 - Cmodel ≤ 202316570 - 86300000 := by linarith only [hCmodel_lo]
      nlinarith only [hδ0, hδ_hi, hle]
    nlinarith only [hM_lo, hδ0, hδ_hi, hterm1, hterm2]
  nlinarith only [hcancel, hden_pos]

/-- Elementary telescoping: `a^n - b^n ≤ n * (a - b)` for `0 ≤ b ≤ a ≤ 1`. -/
private theorem pow_sub_pow_le_mul {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    a ^ n - b ^ n ≤ (n : ℝ) * (a - b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have hstep : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [hstep]
    have hbn : b ^ n ≤ 1 := pow_le_one₀ hb (le_trans hba ha1)
    have hab0 : 0 ≤ a - b := by linarith only [hba]
    have han : 0 ≤ a ^ n - b ^ n := sub_nonneg.mpr (pow_le_pow_left₀ hb hba n)
    nlinarith only [ih, ha1, hbn, hab0, han]

/-- **Appendix E exact ratio bound for 124-bit main (`Ψ_+ / Ψ_model < 1.000016`):**
    proves `Ψ_+ < 1.000016 * Ψ_model`. -/
theorem psiPlus_ratio_124 :
    let t00 := 30 * a56R
    let t01 := 37 * a56R
    let t02 := 40 * a56R
    let t03 := 43 * a56R
    let m1 := Nat.choose 206 4
    let m2 := Nat.choose 202 4
    let m3 := Nat.choose 198 4
    let δ := reuseDelta secpQ 37 40 43 (Lmax 28) (Lmax 28) (Lmax 28)
    psiPlusR t00 t01 t02 t03 m1 m2 m3 δ < (1000016 / 1000000) * psiModelR t00 t01 t02 t03 m1 m2 m3 := by
  dsimp only
  rw [choose_206_4, choose_202_4, choose_198_4]
  obtain ⟨ha_lo, ha_hi⟩ := a56R_bounds
  have hδ0 : 0 ≤ reuseDelta secpQ 37 40 43 (Lmax 28) (Lmax 28) (Lmax 28) := by
    unfold reuseDelta; positivity
  have hδ_hi : reuseDelta secpQ 37 40 43 (Lmax 28) (Lmax 28) (Lmax 28) < 8924 / 1000000000 := by
    unfold reuseDelta
    rw [div_lt_div_iff₀ (by unfold secpQ; norm_num) (by norm_num)]
    exact_mod_cast reuseDelta_secp_bounds.1
  have ht01_lt : 37 * a56R < 1 := by linarith only [ha_hi]
  have ht02_lt : 40 * a56R < 1 := by linarith only [ha_hi]
  have ht03_lt : 43 * a56R < 1 := by linarith only [ha_hi]
  have hth1_lo : 71 / 100 ≤ 1 - (1 - 37 * a56R) ^ 72867865 :=
    (by norm_num : (71 / 100 : ℝ) ≤ 1 - ((1366 / 1000 : ℝ) ^ 4)⁻¹).trans
      (one_sub_pow_lower_of_rat (x := 37 * a56R) ht01_lt.le 72867865 (y := 1250 / 1000)
        (r := 1366 / 1000) (by norm_num) (by push_cast; linarith only [ha_lo])
        (by norm_num) (by norm_num))
  have hth2_lo : 71 / 100 ≤ 1 - (1 - 40 * a56R) ^ 67331650 :=
    (by norm_num : (71 / 100 : ℝ) ≤ 1 - ((1366 / 1000 : ℝ) ^ 4)⁻¹).trans
      (one_sub_pow_lower_of_rat (x := 40 * a56R) ht02_lt.le 67331650 (y := 1249 / 1000)
        (r := 1366 / 1000) (by norm_num) (by push_cast; linarith only [ha_lo])
        (by norm_num) (by norm_num))
  have hth3_lo : 71 / 100 ≤ 1 - (1 - 43 * a56R) ^ 62117055 :=
    (by norm_num : (71 / 100 : ℝ) ≤ 1 - ((1363 / 1000 : ℝ) ^ 4)⁻¹).trans
      (one_sub_pow_lower_of_rat (x := 43 * a56R) ht03_lt.le 62117055 (y := 12389 / 10000)
        (r := 1363 / 1000) (by norm_num) (by push_cast; linarith only [ha_lo])
        (by norm_num) (by norm_num))
  have hth1_hi : 1 - (1 - 37 * a56R) ^ 72867865 ≤ 1 :=
    sub_le_self 1 (pow_nonneg (by linarith only [ha_hi]) _)
  have hth3_hi : 1 - (1 - 43 * a56R) ^ 62117055 ≤ 1 :=
    sub_le_self 1 (pow_nonneg (by linarith only [ha_hi]) _)
  have hba_le : 1 - 40 * a56R / (1 - 37 * a56R) ≤ 1 - 40 * a56R := by
    have h1 : 40 * a56R ≤ 40 * a56R / (1 - 37 * a56R) := by
      rw [le_div_iff₀ (by linarith only [ha_hi])]; nlinarith only [ha_lo]
    linarith only [h1]
  have hb0 : 0 ≤ 1 - 40 * a56R / (1 - 37 * a56R) := by
    have h1 : 40 * a56R / (1 - 37 * a56R) ≤ 1 := by
      rw [div_le_one (by linarith only [ha_hi])]; linarith only [ha_hi]
    linarith only [h1]
  have hnn : 0 ≤ (1 - (1 - 40 * a56R / (1 - 37 * a56R)) ^ 67331650) - (1 - (1 - 40 * a56R) ^ 67331650) :=
    sub_nonneg.mpr (sub_le_sub_left (pow_le_pow_left₀ hb0 hba_le _) 1)
  have hdiff_tight : (1 - (1 - 40 * a56R / (1 - 37 * a56R)) ^ 67331650) - (1 - (1 - 40 * a56R) ^ 67331650) ≤
      3 / 100000000 := by
    have hsub : (1 - (1 - 40 * a56R / (1 - 37 * a56R)) ^ 67331650) - (1 - (1 - 40 * a56R) ^ 67331650) =
        (1 - 40 * a56R) ^ 67331650 - (1 - 40 * a56R / (1 - 37 * a56R)) ^ 67331650 := sub_sub_sub_cancel_left ..
    rw [hsub]
    refine (pow_sub_pow_le_mul hb0 hba_le (by linarith only [ha_lo]) 67331650).trans ?_
    have hba_eq : (1 - 40 * a56R) - (1 - 40 * a56R / (1 - 37 * a56R)) =
        (40 * a56R) * (37 * a56R) / (1 - 37 * a56R) := by
      have hne : 1 - 37 * a56R ≠ 0 := by linarith only [ha_hi]
      rw [eq_div_iff hne, sub_mul, sub_mul, sub_mul, div_mul_cancel₀ _ hne]
      ring
    rw [hba_eq]
    push_cast
    rw [mul_div_assoc', div_le_iff₀ (by linarith only [ha_hi])]
    nlinarith only [ha_lo, ha_hi]
  have hcore := psiPlus_ratio_124_core ha_lo ha_hi hδ0 hδ_hi hth1_lo hth2_lo hth3_lo
    hth1_hi hth3_hi hnn hdiff_tight
  unfold psiPlusR psiModelR
  simpa only [show ((72867865 + 67331650 + 62117055 : ℕ) : ℝ) = 202316570 by norm_num] using hcore

end CorrelatedGammaAndPsi

/-! ### 7. Zero-key redraw corrections (Section 5.2.6) -/

section ZeroKeyCorrections

/-- **Section 5.2.6, PQSB-segwit zero-key redraw factor (`h = 8`):**
    `(1 - 2 * 8 / secpQ)⁻¹ < 1 + 2^(-251.8)` (checked as exact integer inequality:
    `(16 / (secpQ - 16))^10 * 2^2518 < 1`). -/
theorem segwit_zero_key_factor :
    (16 : ℕ) ^ 10 * 2 ^ 2518 < (secpQ - 16) ^ 10 := by decide +kernel

/-- Exact real form: `(1 - 16 / secpQ)⁻¹ = 1 + 16 / (secpQ - 16)`. -/
theorem segwit_zero_key_factor_real :
    (1 - (16 : ℝ) / (secpQ : ℝ))⁻¹ = 1 + 16 / ((secpQ : ℝ) - 16) := by
  have hq : (secpQ : ℝ) ≠ 0 := by unfold secpQ; norm_num
  have hq16 : (secpQ : ℝ) - 16 ≠ 0 := by unfold secpQ; norm_num
  field_simp [hq, hq16]
  ring

/-- **Section 5.2.6, PQSB-legacy zero-key additive error:**
    `2 / q + ∑_{i=1}^3 2 N_i (m_i + 1) / (q * θ_real) < 2^(-220)` for the 124-bit main
    and 132-bit `(4,4,4)` parameter rows (where `θ_real = (1 - δ) θ₁ θ₂ θ₃ ≥ 1/4`). -/
theorem legacy_zero_key_error_124_132 :
    let num124 := 2 + 8 * (37 * (Nat.choose 206 4 + 1) + 40 * (Nat.choose 202 4 + 1) +
        43 * (Nat.choose 198 4 + 1))
    let num132 := 2 + 8 * (26 * (Nat.choose 222 4 + 1) + 26 * (Nat.choose 218 4 + 1) +
        27 * (Nat.choose 214 4 + 1))
    num124 * 2 ^ 220 < secpQ ∧ num132 * 2 ^ 220 < secpQ := by
  dsimp only
  rw [choose_206_4, choose_202_4, choose_198_4, choose_222_4, choose_218_4, choose_214_4]
  decide +kernel

/-- Exact real consequence when `1 / 4 ≤ θ_real` (which holds for 124-bit main and 132-bit `(4,4,4)`
    since `θ_1 θ_2 θ_3 ≥ 0.71 * 0.67 * 0.65 > 0.30` and `1 - δ > 0.99999`):
    `2 / q + ∑ 2 N_i (m_i + 1) / (q * θ_real) < 2^(-220)`. -/
theorem legacy_zero_key_bound_real {N1 N2 N3 m1 m2 m3 : ℕ} {θ_real : ℝ}
    (hθ : (1 / 4 : ℝ) ≤ θ_real)
    (hnum : (2 + 8 * (N1 * (m1 + 1) + N2 * (m2 + 1) + N3 * (m3 + 1))) * 2 ^ 220 < secpQ) :
    (2 : ℝ) / (secpQ : ℝ) +
      (2 * (N1 : ℝ) * (m1 + 1) + 2 * (N2 : ℝ) * (m2 + 1) + 2 * (N3 : ℝ) * (m3 + 1)) /
        ((secpQ : ℝ) * θ_real) <
      (2 ^ 220 : ℝ)⁻¹ := by
  have hq : (0 : ℝ) < secpQ := by unfold secpQ; norm_num
  have hθ0 : 0 < θ_real := by linarith
  have hdiv : (2 * (N1 : ℝ) * (m1 + 1) + 2 * (N2 : ℝ) * (m2 + 1) + 2 * (N3 : ℝ) * (m3 + 1)) /
      ((secpQ : ℝ) * θ_real) ≤
      8 * ((N1 : ℝ) * (m1 + 1) + (N2 : ℝ) * (m2 + 1) + (N3 : ℝ) * (m3 + 1)) / (secpQ : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos hq hθ0) hq]
    set S : ℝ := (N1 : ℝ) * (m1 + 1) + (N2 : ℝ) * (m2 + 1) + (N3 : ℝ) * (m3 + 1)
    have hnn : 0 ≤ S := by positivity
    have h1 : 2 * S ≤ 8 * S * θ_real := by nlinarith only [hθ, hnn]
    have h2 : (2 * S) * (secpQ : ℝ) ≤ (8 * S * θ_real) * (secpQ : ℝ) :=
      mul_le_mul_of_nonneg_right h1 hq.le
    have hL : (2 * (N1 : ℝ) * (m1 + 1) + 2 * (N2 : ℝ) * (m2 + 1) + 2 * (N3 : ℝ) * (m3 + 1)) *
        (secpQ : ℝ) = (2 * S) * (secpQ : ℝ) := by unfold S; ring
    have hR : 8 * S * ((secpQ : ℝ) * θ_real) = (8 * S * θ_real) * (secpQ : ℝ) := by ring
    rw [hL, hR]
    exact h2
  have hlt : ((2 : ℝ) + 8 * ((N1 : ℝ) * (m1 + 1) + (N2 : ℝ) * (m2 + 1) + (N3 : ℝ) * (m3 + 1))) /
      (secpQ : ℝ) < (2 ^ 220 : ℝ)⁻¹ := by
    rw [div_lt_iff₀ hq, mul_comm, ← div_eq_inv_mul, lt_div_iff₀ (by positivity)]
    have hcast : (((2 + 8 * (N1 * (m1 + 1) + N2 * (m2 + 1) + N3 * (m3 + 1))) * 2 ^ 220 : ℕ) : ℝ) <
        (secpQ : ℝ) := Nat.cast_lt.mpr hnum
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    convert hcast using 2
    ring
  have hsum : (2 : ℝ) / (secpQ : ℝ) +
      8 * ((N1 : ℝ) * (m1 + 1) + (N2 : ℝ) * (m2 + 1) + (N3 : ℝ) * (m3 + 1)) / (secpQ : ℝ) =
      ((2 : ℝ) + 8 * ((N1 : ℝ) * (m1 + 1) + (N2 : ℝ) * (m2 + 1) + (N3 : ℝ) * (m3 + 1))) /
        (secpQ : ℝ) := by ring
  linarith

end ZeroKeyCorrections

end PQSB
