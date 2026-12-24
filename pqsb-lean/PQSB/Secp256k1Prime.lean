/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Kernel-checked primality proofs for the secp256k1 group order `secpQ` and coordinate-field
modulus `secpP`, discharging the `[Fact secpQ.Prime]` assumption of `PQSB.Params` and
providing `Field (ZMod secpP)` for the concrete elliptic curve instance in `PQSB.Secp256k1`.

Method: classical Pocklington's theorem (1914) combined with a verified binary modular
exponentiation function `modPow`. Every arithmetic side condition is checked by the Lean
kernel (`decide +kernel`, zero `native_decide`, zero custom axioms).
-/
module

public import PQSB.Params
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace PQSB

/-! ### Verified binary modular exponentiation -/

/-- Binary modular exponentiation `a ^ e % m` suitable for fast kernel reduction. -/
def modPow (a e m : ℕ) : ℕ :=
  if h : e = 0 then
    1 % m
  else
    let half := modPow a (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * a) % m
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem modPow_eq (a e m : ℕ) : modPow a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    unfold modPow
    split_ifs with h0 hpar
    · subst h0; simp
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he, pow_add]
      rw [Nat.mul_mod]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      rw [ih (e / 2) hlt]
      have he : e = (e / 2 + e / 2) + 1 := by omega
      conv_rhs => rw [he, pow_add, pow_one, pow_add]
      rw [Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2)) a m, Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2)) m]
      simp

/-! ### Pocklington's primality theorem -/

/-- Product of prime powers `∏ (q, e) ∈ qs, q ^ e`. -/
def prodPow (qs : List (ℕ × ℕ)) : ℕ :=
  qs.foldr (fun pe acc => pe.1 ^ pe.2 * acc) 1

private theorem dvd_prodPow_of_mem : ∀ {qs : List (ℕ × ℕ)} {q e : ℕ},
    (q, e) ∈ qs → q ^ e ∣ prodPow qs
  | [], _, _, h => nomatch h
  | (q', e') :: rest, q, e, h => by
    simp only [prodPow, List.foldr_cons]
    rcases List.mem_cons.mp h with hEq | hMem
    · cases hEq
      exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (dvd_prodPow_of_mem hMem) _

private theorem prodPow_dvd_of_forall : ∀ {qs : List (ℕ × ℕ)} {d : ℕ},
    (∀ pe ∈ qs, pe.1.Prime) →
    (qs.map Prod.fst).Nodup →
    (∀ pe ∈ qs, pe.1 ^ pe.2 ∣ d) →
    prodPow qs ∣ d
  | [], _, _, _, _ => one_dvd _
  | (q, e) :: rest, d, hpr, hnd, hdvd => by
    simp only [prodPow, List.foldr_cons]
    have hq_pr : q.Prime := hpr (q, e) (by simp)
    have hnd_cons : q ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by
      simpa [List.map_cons, List.nodup_cons] using hnd
    have hrest_pr : ∀ pe ∈ rest, pe.1.Prime := fun pe hpe => hpr pe (by simp [hpe])
    have hrest_dvd : prodPow rest ∣ d :=
      prodPow_dvd_of_forall hrest_pr hnd_cons.2 (fun pe hpe => hdvd pe (by simp [hpe]))
    have hqe_dvd : q ^ e ∣ d := hdvd (q, e) (by simp)
    have hcop : Nat.Coprime (q ^ e) (prodPow rest) := by
      apply Nat.Coprime.pow_left
      suffices ∀ (l : List (ℕ × ℕ)), (∀ pe ∈ l, pe.1.Prime) → q ∉ l.map Prod.fst →
          Nat.Coprime q (prodPow l) by
        exact this rest hrest_pr hnd_cons.1
      intro l
      induction l with
      | nil => intros; exact Nat.coprime_one_right q
      | cons pe tl ih =>
        intro hl hnot
        simp only [prodPow, List.foldr_cons]
        have hpe_pr : pe.1.Prime := hl pe (by simp)
        have hne : q ≠ pe.1 := fun h => hnot (by simp [h])
        have hcop1 : Nat.Coprime q pe.1 := (hq_pr.coprime_iff_not_dvd).mpr fun hd =>
          hne ((hpe_pr.eq_one_or_self_of_dvd q hd).resolve_left hq_pr.ne_one)
        exact Nat.Coprime.mul_right (hcop1.pow_right pe.2)
          (ih (fun x hx => hl x (by simp [hx])) (fun h => hnot (by simp [h])))
    exact hcop.mul_dvd_of_dvd_of_dvd hqe_dvd hrest_dvd

/-- **Pocklington's primality test (1914):** if `F = ∏_{(q,e) ∈ qs} q^e` divides `n - 1`
    with `F^2 > n`, `a^(n - 1) ≡ 1 (mod n)`, and `gcd(a^((n - 1) / q) - 1, n) = 1` for every
    prime factor `q` of `F`, then `n` is prime. -/
theorem pocklington_prime (n a F : ℕ) (qs : List (ℕ × ℕ))
    (hn : 1 < n)
    (hF_eq : F = prodPow qs)
    (hF_dvd : F ∣ n - 1)
    (hF_sq : n < F * F)
    (hnd : (qs.map Prod.fst).Nodup)
    (hqs_prime : ∀ pe ∈ qs, pe.1.Prime)
    (ha : modPow a (n - 1) n = 1)
    (hgcd : ∀ pe ∈ qs, Nat.gcd (modPow a ((n - 1) / pe.1) n - 1) n = 1) :
    n.Prime := by
  by_contra hnot
  set p := n.minFac with hp_def
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hp_sq : p * p ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnot
  -- Work in `(ZMod p)ˣ`
  have ha_mod : a ^ (n - 1) % n = 1 := by rw [← modPow_eq]; exact ha
  have hpow_zmod : ((a : ZMod p) ^ (n - 1)) = 1 := by
    have h1 : (a ^ (n - 1) : ℕ) % p = 1 % p := by
      have hmod := Nat.mod_mod_of_dvd (a ^ (n - 1)) hp_dvd
      rw [ha_mod] at hmod
      exact hmod.symm
    have h2 : ((a ^ (n - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ p).mpr h1
    simpa [Nat.cast_pow, Nat.cast_one] using h2
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro h0
    have hnm1 : n - 1 ≠ 0 := by omega
    rw [h0, zero_pow hnm1] at hpow_zmod
    exact zero_ne_one hpow_zmod
  let u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha_ne
  have hu_pow : u ^ (n - 1) = 1 := by
    ext
    simpa [u] using hpow_zmod
  set d := orderOf u with hd_def
  have hd_pos : 0 < d := orderOf_pos u
  have hd_dvd_nm1 : d ∣ n - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hd_dvd_pm1 : d ∣ p - 1 := by
    have h := orderOf_dvd_card (x := u)
    rwa [ZMod.card_units] at h
  -- Show `q ^ e ∣ d` for every `(q, e) ∈ qs`
  have hqe_dvd_d : ∀ pe ∈ qs, pe.1 ^ pe.2 ∣ d := by
    intro ⟨q, e⟩ hmem
    have hq_pr : q.Prime := hqs_prime (q, e) hmem
    have hqe_dvd_F : q ^ e ∣ F := hF_eq ▸ dvd_prodPow_of_mem hmem
    have hqe_dvd_nm1 : q ^ e ∣ n - 1 := dvd_trans hqe_dvd_F hF_dvd
    by_cases he0 : e = 0
    · subst he0; simp
    have hq_dvd_nm1 : q ∣ n - 1 := dvd_trans (dvd_pow_self q he0) hqe_dvd_nm1
    by_contra hndvd
    have hnm1_ne : n - 1 ≠ 0 := by omega
    have hd_ne : d ≠ 0 := Nat.pos_iff_ne_zero.mp hd_pos
    have hlt_fac : d.factorization q < (n - 1).factorization q := by
      have hle_e : e ≤ (n - 1).factorization q := by
        rw [hq_pr.pow_dvd_iff_le_factorization hnm1_ne] at hqe_dvd_nm1
        exact hqe_dvd_nm1
      have hlt_e : d.factorization q < e := by
        rw [hq_pr.pow_dvd_iff_le_factorization hd_ne] at hndvd
        omega
      omega
    have hd_dvd_div : d ∣ (n - 1) / q := by
      have hdiv_ne : (n - 1) / q ≠ 0 := by
        obtain ⟨k, hk⟩ := hq_dvd_nm1
        have hk0 : k ≠ 0 := by intro hk0; simp [hk0] at hk; omega
        rw [hk, Nat.mul_div_cancel_left k hq_pr.pos]
        exact hk0
      rw [← Nat.factorization_le_iff_dvd hd_ne hdiv_ne]
      intro r
      have hfac_div : ((n - 1) / q).factorization r =
          (n - 1).factorization r - q.factorization r := by
        have h := Nat.factorization_div hq_dvd_nm1
        simpa using congrArg (fun f => f r) h
      rw [hfac_div]
      by_cases hrq : r = q
      · subst hrq
        rw [hq_pr.factorization_self]
        omega
      · have hq0 : q.factorization r = 0 := by
          simp [hq_pr.factorization, Ne.symm hrq]
        rw [hq0, Nat.sub_zero]
        exact (Nat.factorization_le_iff_dvd hd_ne hnm1_ne).mpr hd_dvd_nm1 r
    have hu_div : u ^ ((n - 1) / q) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hd_dvd_div
    have hpow_div_zmod : ((a ^ ((n - 1) / q) : ℕ) : ZMod p) = 1 := by
      have h := congrArg Units.val hu_div
      simpa [u, Nat.cast_pow] using h
    set m := modPow a ((n - 1) / q) n with hm_def
    have hm_eq : m = a ^ ((n - 1) / q) % n := modPow_eq a ((n - 1) / q) n
    have hm_zmod : (m : ZMod p) = 1 := by
      have hmod : m % p = (a ^ ((n - 1) / q)) % p := by
        rw [hm_eq]
        exact Nat.mod_mod_of_dvd _ hp_dvd
      have hcast : (m : ZMod p) = ((a ^ ((n - 1) / q) : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hmod
      rw [hcast, hpow_div_zmod]
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, Nat.cast_zero] at hm_zmod
      exact zero_ne_one hm_zmod
    have hp_dvd_m1 : p ∣ m - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [Nat.cast_sub hm_pos, hm_zmod, Nat.cast_one, sub_self]
    have hp_dvd_gcd : p ∣ Nat.gcd (m - 1) n := Nat.dvd_gcd hp_dvd_m1 hp_dvd
    rw [hgcd (q, e) hmem] at hp_dvd_gcd
    exact hp_prime.not_dvd_one hp_dvd_gcd
  -- Therefore `F ∣ d ∣ p - 1`, contradicting `p^2 ≤ n < F^2`
  have hF_dvd_d : F ∣ d := hF_eq ▸ prodPow_dvd_of_forall hqs_prime hnd hqe_dvd_d
  have hF_dvd_pm1 : F ∣ p - 1 := dvd_trans hF_dvd_d hd_dvd_pm1
  have hpm1_pos : 0 < p - 1 := by
    have := hp_prime.two_le
    omega
  have hF_le_pm1 : F ≤ p - 1 := Nat.le_of_dvd hpm1_pos hF_dvd_pm1
  have hF_lt_p : F < p := by omega
  have hF_sq_lt : F * F < p * p := Nat.mul_lt_mul_of_lt_of_lt hF_lt_p hF_lt_p
  omega

/-! ### Primality certificate for `secpQ` -/

private theorem prime_1871 : Nat.Prime 1871 := by norm_num
private theorem prime_9349 : Nat.Prime 9349 := by norm_num
private theorem prime_28181 : Nat.Prime 28181 := by norm_num
private theorem prime_120233 : Nat.Prime 120233 := by norm_num

private theorem prime_1627771 : Nat.Prime 1627771 := by
  refine pocklington_prime 1627771 2 1871 [(1871, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro pe hpe
  simp only [List.mem_singleton] at hpe
  subst hpe; exact prime_1871

private theorem prime_44706919 : Nat.Prime 44706919 := by
  refine pocklington_prime 44706919 2 9349 [(9349, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro pe hpe
  simp only [List.mem_singleton] at hpe
  subst hpe; exact prime_9349

private theorem prime_545358713 : Nat.Prime 545358713 := by
  refine pocklington_prime 545358713 2 28181 [(28181, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro pe hpe
  simp only [List.mem_singleton] at hpe
  subst hpe; exact prime_28181

private theorem prime_297159362677 : Nat.Prime 297159362677 := by
  refine pocklington_prime 297159362677 2 1627771 [(1627771, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro pe hpe
  simp only [List.mem_singleton] at hpe
  subst hpe; exact prime_1627771

private theorem prime_174723607534414371449 : Nat.Prime 174723607534414371449 := by
  refine pocklington_prime 174723607534414371449 2 5375246992127
    [(44706919, 1), (120233, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact prime_44706919
  · exact prime_120233

private theorem prime_29047611873442575647497758179 :
    Nat.Prime 29047611873442575647497758179 := by
  refine pocklington_prime 29047611873442575647497758179 2 162058447585428954701
    [(297159362677, 1), (545358713, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact prime_297159362677
  · exact prime_545358713

private theorem prime_341948486974166000522343609283189 :
    Nat.Prime 341948486974166000522343609283189 := by
  refine pocklington_prime 341948486974166000522343609283189 2
    29047611873442575647497758179 [(29047611873442575647497758179, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro pe hpe
  simp only [List.mem_singleton] at hpe
  subst hpe; exact prime_29047611873442575647497758179

/-- **Kernel-checked primality of the secp256k1 group order `secpQ`.** -/
theorem secpQ_prime : secpQ.Prime := by
  refine pocklington_prime secpQ 2
    59746473235060985162263246577491932178200490877270861
    [(341948486974166000522343609283189, 1), (174723607534414371449, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact prime_341948486974166000522343609283189
  · exact prime_174723607534414371449

/-- Typeclass instance discharging `[Fact secpQ.Prime]` across `PQSB`. -/
instance instFactSecpQPrime : Fact secpQ.Prime := ⟨secpQ_prime⟩

/-! ### Primality certificate for `secpP` -/

private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_20113 : Nat.Prime 20113 := by norm_num
private theorem prime_96557 : Nat.Prime 96557 := by norm_num

private theorem prime_1206781 : Nat.Prime 1206781 := by
  refine pocklington_prime 1206781 2 20113 [(20113, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro pe hpe
  simp only [List.mem_singleton] at hpe
  subst hpe; exact prime_20113

private theorem prime_7240687 : Nat.Prime 7240687 := by
  refine pocklington_prime 7240687 2 1206781 [(1206781, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro pe hpe
  simp only [List.mem_singleton] at hpe
  subst hpe; exact prime_1206781

private theorem prime_107590001 : Nat.Prime 107590001 := by
  refine pocklington_prime 107590001 2 33125 [(5, 4), (53, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact prime_5
  · exact prime_53

private theorem prime_255515944373312847190720520512484175977 :
    Nat.Prime 255515944373312847190720520512484175977 := by
  refine pocklington_prime 255515944373312847190720520512484175977 2
    75220367286300824659 [(107590001, 1), (7240687, 1), (96557, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact prime_107590001
  · exact prime_7240687
  · exact prime_96557

private theorem prime_secpP_p1 :
    Nat.Prime 205115282021455665897114700593932402728804164701536103180137503955397371 := by
  refine pocklington_prime
    205115282021455665897114700593932402728804164701536103180137503955397371 2
    255515944373312847190720520512484175977
    [(255515944373312847190720520512484175977, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro pe hpe
  simp only [List.mem_singleton] at hpe
  subst hpe; exact prime_255515944373312847190720520512484175977

/-- **Kernel-checked primality of the secp256k1 coordinate-field modulus `secpP`.** -/
theorem secpP_prime : secpP.Prime := by
  refine pocklington_prime secpP 2
    205115282021455665897114700593932402728804164701536103180137503955397371
    [(205115282021455665897114700593932402728804164701536103180137503955397371, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro pe hpe
  simp only [List.mem_singleton] at hpe
  subst hpe; exact prime_secpP_p1

/-- Typeclass instance giving `Field (ZMod secpP)`. -/
instance instFactSecpPPrime : Fact secpP.Prime := ⟨secpP_prime⟩

end PQSB
