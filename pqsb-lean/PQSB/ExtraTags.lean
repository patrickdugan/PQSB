/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Standalone `Δ_54` bound plus full formalization of the two additional `implementation-app`
P2WSH tag layouts from `qsb2/p2wsh_tags.py` and `docs/tags.md` not covered by
`MultiPins113.lean`:
1. Standalone `Delta_54`: `2^(-121.418) < Δ_54 < 2^(-121.417)` (completing the Appendix A.4
   table through `D = 54`, used by levels 95 and 96).
2. **`AlBllCllllf` / `224`** (`N = 113`, `h = 8`, `c = 3`, `cap = 2`, levels `79, 87, 95`):
   pool rule, depth-driven rule, forward/converse equivalence, arrangements, `relaxed_alpha`,
   exact secp256k1 bounds (`2^-79`, `2^-87`, `2^-95`), unconditional secp256k1 corollaries via
   `secp256k1CurveData`, op/byte/depth resource counts (201 ops, 2,686 bytes), and concrete
   test vectors.
3. **`AllBlClllllf` / `424`** (`N = 82`, `h = 9`, `c = 3`, `cap = 4`, levels `77, 85, 93`):
   pool rule, depth-driven rule, forward/converse equivalence, arrangements, `relaxed_alpha`,
   exact secp256k1 bounds (`2^-77`, `2^-85`, `2^-93`), unconditional secp256k1 corollaries via
   `secp256k1CurveData`, packing condition, `(82)_9`, raw nonce counts, op/byte/depth resource
   counts (201 ops, 2,036 bytes, exact cap at `N = 82`), and concrete test vectors.
-/
module

public import PQSB.Secp256k1

@[expose] public section

set_option exponentiation.threshold 600
set_option linter.concreteInstances false

namespace PQSB

open Finset

/-! ### Standalone `Δ_54` (completing Appendix A.4 through `D = 54`) -/

set_option maxRecDepth 100000 in
/-- `Δ_54 ≈ 2^(-121.417)`: `2^(-121.418) < Δ_54 < 2^(-121.417)`. -/
theorem Delta_54 : excNum 54 ^ 1000 * 2 ^ 121417 < (secpQ ^ 2) ^ 1000
    ∧ (secpQ ^ 2) ^ 1000 < excNum 54 ^ 1000 * 2 ^ 121418 := by decide +kernel

/-- Exact `4 * L_{54 - 28}` table identity extending `four_Lmax_table` to `D = 54`. -/
theorem four_Lmax_54 :
    4 * Lmax (54 - 28) * 2 ^ (8 * (59 - 54) + 7) = 2 ^ 256 - 2 ^ (8 * (59 - 54) + 9) := by
  decide +kernel

/-! ### Layout 1: `AlBllCllllf` / `224` (`N = 113, h = 8, c = 3, cap = 2`, levels 79, 87, 95) -/

section Tag224

variable {α : Type*} [DecidableEq α]

/-- `u_ℓ` above-pool counts for `AlBllCllllf 224`: `[1, 2, 1, 3, 2, 1, 0, 0]`. -/
def tag224Above : Fin 8 → ℕ := ![1, 2, 1, 3, 2, 1, 0, 0]

/-- Pool depth `j_ℓ = w_ℓ - u_ℓ` for `AlBllCllllf 224`. -/
def tag224Depth (w : Fin 8 → ℕ) (ℓ : Fin 8) : ℤ := (w ℓ : ℤ) - tag224Above ℓ

/-- Pin 1 (`A`, join `'2'`, positions `{6, 0}`, `above = 2`): `|w_6 - w_0| - 2`. -/
def tag224Join1 (w : Fin 8 → ℕ) : ℤ := (((w 6 : ℤ) - w 0).natAbs : ℤ) - 2

/-- Pin 2 (`B`, join `'2'`, positions `{2, 1}`, `above = 3`): `|w_2 - w_1| - 3`. -/
def tag224Join2 (w : Fin 8 → ℕ) : ℤ := (((w 2 : ℤ) - w 1).natAbs : ℤ) - 3

/-- Pin 3 (`C`, join `'4'`, positions `{5, 4, 3}`, `above = 4`): `(w_5 - w_4 + w_3) - 4`. -/
def tag224Join3 (w : Fin 8 → ℕ) : ℤ := ((w 5 : ℤ) - w 4 + w 3) - 4

/-- Witness numbers `w_ℓ = j_ℓ + u_ℓ` for `AlBllCllllf 224`. -/
def tag224Numbers (j : Fin 8 → ℕ) : Fin 8 → ℕ := fun ℓ => j ℓ + tag224Above ℓ

/-- Pool rule as a check for `AlBllCllllf 224` (`T0, l0, T1, l1, l2, T2, l3, l4, l5, l6, f7`). -/
def tag224PoolRun (pool : List α) (es : Fin 8 → α) (ts : Fin 3 → α) :
    Option ((Fin 8 → ℕ) × List α) :=
  (takeEntry pool (ts 0)).bind fun rt0 =>
  (takeEntry rt0.2 (es 0)).bind fun r0 =>
  (takeEntry r0.2 (ts 1)).bind fun rt1 =>
  (takeEntry rt1.2 (es 1)).bind fun r1 =>
  (takeEntry r1.2 (es 2)).bind fun r2 =>
  (takeEntry r2.2 (ts 2)).bind fun rt2 =>
  (takeEntry rt2.2 (es 3)).bind fun r3 =>
  (takeEntry r3.2 (es 4)).bind fun r4 =>
  (takeEntry r4.2 (es 5)).bind fun r5 =>
  (takeEntry r5.2 (es 6)).bind fun r6 =>
  (takeEntry r6.2 (es 7)).bind fun r7 =>
  let w := tag224Numbers ![r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1]
  if (rt0.1 : ℤ) = tag224Join1 w ∧ (rt1.1 : ℤ) = tag224Join2 w ∧ (rt2.1 : ℤ) = tag224Join3 w then
    some (w, r7.2)
  else none

/-- Depth-driven pool rule of the `AlBllCllllf 224` script. -/
def tag224PoolRunDepth (pool : List α) (w : Fin 8 → ℕ) :
    Option ((Fin 8 → α) × (Fin 3 → α) × List α) :=
  (takeAtIdx pool (tag224Join1 w)).bind fun rt0 =>
  (takeAtIdx rt0.2 (tag224Depth w 0)).bind fun r0 =>
  (takeAtIdx r0.2 (tag224Join2 w)).bind fun rt1 =>
  (takeAtIdx rt1.2 (tag224Depth w 1)).bind fun r1 =>
  (takeAtIdx r1.2 (tag224Depth w 2)).bind fun r2 =>
  (takeAtIdx r2.2 (tag224Join3 w)).bind fun rt2 =>
  (takeAtIdx rt2.2 (tag224Depth w 3)).bind fun r3 =>
  (takeAtIdx r3.2 (tag224Depth w 4)).bind fun r4 =>
  (takeAtIdx r4.2 (tag224Depth w 5)).bind fun r5 =>
  (takeAtIdx r5.2 (tag224Depth w 6)).bind fun r6 =>
  (takeAtIdx r6.2 (tag224Depth w 7)).map fun r7 =>
  (![r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1], ![rt0.1, rt1.1, rt2.1], r7.2)

theorem tag224PoolRun_eq_some_iff {pool : List α} {es : Fin 8 → α} {ts : Fin 3 → α}
    {w : Fin 8 → ℕ} {rest : List α} :
    tag224PoolRun pool es ts = some (w, rest) ↔
      ∃ p0 rt0 j0 p1 p2 rt1 j1 p3 j2 p4 p5 rt2 j3 p6 j4 p7 j5 p8 j6 p9 j7,
        takeEntry pool (ts 0) = some (p0, rt0) ∧
        takeEntry rt0 (es 0) = some (j0, p1) ∧
        takeEntry p1 (ts 1) = some (p2, rt1) ∧
        takeEntry rt1 (es 1) = some (j1, p3) ∧
        takeEntry p3 (es 2) = some (j2, p4) ∧
        takeEntry p4 (ts 2) = some (p5, rt2) ∧
        takeEntry rt2 (es 3) = some (j3, p6) ∧
        takeEntry p6 (es 4) = some (j4, p7) ∧
        takeEntry p7 (es 5) = some (j5, p8) ∧
        takeEntry p8 (es 6) = some (j6, p9) ∧
        takeEntry p9 (es 7) = some (j7, rest) ∧
        w = tag224Numbers ![j0, j1, j2, j3, j4, j5, j6, j7] ∧
        (p0 : ℤ) = tag224Join1 w ∧ (p2 : ℤ) = tag224Join2 w ∧ (p5 : ℤ) = tag224Join3 w := by
  unfold tag224PoolRun
  constructor
  · intro h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨p0, rt0⟩, h0, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨j0, p1⟩, h1, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨p2, rt1⟩, h2, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨j1, p3⟩, h3, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨j2, p4⟩, h4, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨p5, rt2⟩, h5, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨j3, p6⟩, h6, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨j4, p7⟩, h7, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨j5, p8⟩, h8, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨j6, p9⟩, h9, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨j7, r⟩, h10, hite⟩
    dsimp only at hite
    split_ifs at hite with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hite
    obtain ⟨rfl, rfl⟩ := hite
    exact ⟨p0, rt0, j0, p1, p2, rt1, j1, p3, j2, p4, p5, rt2, j3, p6, j4, p7, j5, p8, j6, p9, j7,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, rfl, hc.1, hc.2.1, hc.2.2⟩
  · rintro ⟨p0, rt0, j0, p1, p2, rt1, j1, p3, j2, p4, p5, rt2, j3, p6, j4, p7, j5, p8, j6, p9, j7,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, rfl, c1, c2, c3⟩
    rw [h0, Option.bind_some, h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some,
      h4, Option.bind_some, h5, Option.bind_some, h6, Option.bind_some, h7, Option.bind_some,
      h8, Option.bind_some, h9, Option.bind_some, h10, Option.bind_some]
    dsimp only
    simp [c1, c2, c3]

/-- Permutation invariant of `tag224PoolRun`: the 8 opened entries, 3 tags, and surviving pool
    permute the original pool. -/
theorem tag224PoolRun_perm {pool : List α} {es : Fin 8 → α} {ts : Fin 3 → α}
    {w : Fin 8 → ℕ} {rest : List α} (h : tag224PoolRun pool es ts = some (w, rest)) :
    (List.ofFn es ++ List.ofFn ts ++ rest).Perm pool := by
  obtain ⟨p0, rt0, j0, p1, p2, rt1, j1, p3, j2, p4, p5, rt2, j3, p6, j4, p7, j5, p8, j6, p9, j7,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -, -, -⟩ := tag224PoolRun_eq_some_iff.mp h
  have s0 := takeEntry_perm h0
  have s1 := takeEntry_perm h1
  have s2 := takeEntry_perm h2
  have s3 := takeEntry_perm h3
  have s4 := takeEntry_perm h4
  have s5 := takeEntry_perm h5
  have s6 := takeEntry_perm h6
  have s7 := takeEntry_perm h7
  have s8 := takeEntry_perm h8
  have s9 := takeEntry_perm h9
  have s10 := takeEntry_perm h10
  have hchain : (ts 0 :: es 0 :: ts 1 :: es 1 :: es 2 :: ts 2 :: es 3 :: es 4 :: es 5 :: es 6 ::
      es 7 :: rest).Perm pool :=
    (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
        s10)))))))))).trans
    ((List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ s9))))))))).trans
    ((List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ s8)))))))).trans
    ((List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
      (List.Perm.cons _ (List.Perm.cons _ s7))))))).trans
    ((List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
      (List.Perm.cons _ s6)))))).trans
    ((List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
      s5))))).trans
    ((List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ s4)))).trans
    ((List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ s3))).trans
    ((List.Perm.cons _ (List.Perm.cons _ s2)).trans
    ((List.Perm.cons _ s1).trans s0)))))))))
  refine List.Perm.trans ?_ hchain
  have he : List.ofFn es = [es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7] := by
    simp [List.ofFn_succ]
  have ht : List.ofFn ts = [ts 0, ts 1, ts 2] := by simp [List.ofFn_succ]
  rw [he, ht]
  simp only [List.cons_append, List.nil_append]
  have hmove0 : (es 0 :: es 1 :: es 2 :: es 3 :: es 4 :: es 5 :: es 6 :: es 7 ::
      ts 0 :: ts 1 :: ts 2 :: rest).Perm
      (ts 0 :: es 0 :: es 1 :: es 2 :: es 3 :: es 4 :: es 5 :: es 6 :: es 7 ::
      ts 1 :: ts 2 :: rest) :=
    List.perm_middle (l₁ := [es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7])
  refine hmove0.trans (List.Perm.cons _ (List.Perm.cons _ ?_))
  have hmove1 : (es 1 :: es 2 :: es 3 :: es 4 :: es 5 :: es 6 :: es 7 ::
      ts 1 :: ts 2 :: rest).Perm
      (ts 1 :: es 1 :: es 2 :: es 3 :: es 4 :: es 5 :: es 6 :: es 7 :: ts 2 :: rest) :=
    List.perm_middle (l₁ := [es 1, es 2, es 3, es 4, es 5, es 6, es 7])
  refine hmove1.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_)))
  exact List.perm_middle (l₁ := [es 3, es 4, es 5, es 6, es 7])

theorem tag224PoolRun_length {pool : List α} {es : Fin 8 → α} {ts : Fin 3 → α}
    {w : Fin 8 → ℕ} {rest : List α} (h : tag224PoolRun pool es ts = some (w, rest)) :
    rest.length = pool.length - 11 := by
  have hlen := (tag224PoolRun_perm h).length_eq
  simp only [List.length_append, List.length_ofFn] at hlen
  omega

/-- Forward equivalence for `AlBllCllllf 224`: depth-driven script run implies check. -/
theorem tag224PoolRun_of_depth {pool : List α} (hnd : pool.Nodup) {w : Fin 8 → ℕ}
    {es : Fin 8 → α} {ts : Fin 3 → α} {rest : List α}
    (h : tag224PoolRunDepth pool w = some (es, ts, rest)) :
    tag224PoolRun pool es ts = some (w, rest) := by
  unfold tag224PoolRunDepth at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨t0, p1⟩, ht0, ⟨e0, p2⟩, h0, ⟨t1, p3⟩, ht1, ⟨e1, p4⟩, h1, ⟨e2, p5⟩, h2,
    ⟨t2, p6⟩, ht2, ⟨e3, p7⟩, h3, ⟨e4, p8⟩, h4, ⟨e5, p9⟩, h5, ⟨e6, p10⟩, h6,
    ⟨e7, r⟩, h7, rfl, rfl, rfl⟩ := h
  obtain ⟨n0, k0, d0⟩ := takeEntry_of_takeAtIdx hnd ht0
  obtain ⟨n1, k1, d1⟩ := takeEntry_of_takeAtIdx d0 h0
  obtain ⟨n2, k2, d2⟩ := takeEntry_of_takeAtIdx d1 ht1
  obtain ⟨n3, k3, d3⟩ := takeEntry_of_takeAtIdx d2 h1
  obtain ⟨n4, k4, d4⟩ := takeEntry_of_takeAtIdx d3 h2
  obtain ⟨n5, k5, d5⟩ := takeEntry_of_takeAtIdx d4 ht2
  obtain ⟨n6, k6, d6⟩ := takeEntry_of_takeAtIdx d5 h3
  obtain ⟨n7, k7, d7⟩ := takeEntry_of_takeAtIdx d6 h4
  obtain ⟨n8, k8, d8⟩ := takeEntry_of_takeAtIdx d7 h5
  obtain ⟨n9, k9, d9⟩ := takeEntry_of_takeAtIdx d8 h6
  obtain ⟨n10, k10, -⟩ := takeEntry_of_takeAtIdx d9 h7
  have hw : tag224Numbers ![(tag224Depth w 0).toNat, (tag224Depth w 1).toNat,
      (tag224Depth w 2).toNat, (tag224Depth w 3).toNat, (tag224Depth w 4).toNat,
      (tag224Depth w 5).toNat, (tag224Depth w 6).toNat, (tag224Depth w 7).toNat] = w := by
    funext ℓ
    fin_cases ℓ <;> simp [tag224Numbers, tag224Depth, tag224Above] at * <;> omega
  refine tag224PoolRun_eq_some_iff.mpr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, hw.symm, ?_, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg n0]
  · rw [Int.toNat_of_nonneg n2]
  · rw [Int.toNat_of_nonneg n5]

/-- Converse equivalence for `AlBllCllllf 224`: accepted check runs under depth-driven script. -/
theorem tag224PoolRunDepth_of_tag224PoolRun {pool : List α} {es : Fin 8 → α} {ts : Fin 3 → α}
    {w : Fin 8 → ℕ} {rest : List α} (h : tag224PoolRun pool es ts = some (w, rest)) :
    tag224PoolRunDepth pool w = some (es, ts, rest) := by
  obtain ⟨p0, rt0, j0, p1, p2, rt1, j1, p3, j2, p4, p5, rt2, j3, p6, j4, p7, j5, p8, j6, p9, j7,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, rfl, c1, c2, c3⟩ := tag224PoolRun_eq_some_iff.mp h
  have hd : ∀ ℓ : Fin 8, tag224Depth (tag224Numbers ![j0, j1, j2, j3, j4, j5, j6, j7]) ℓ
      = ((![j0, j1, j2, j3, j4, j5, j6, j7] ℓ : ℕ) : ℤ) := by
    intro ℓ; simp [tag224Depth, tag224Numbers]
  have hes : ![es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7] = es := by
    funext i; fin_cases i <;> rfl
  have hts : ![ts 0, ts 1, ts 2] = ts := by
    funext i; fin_cases i <;> rfl
  unfold tag224PoolRunDepth
  rw [← c1, takeAtIdx_of_takeEntry h0, Option.bind_some, hd 0]
  simp only [Matrix.cons_val_zero]
  rw [takeAtIdx_of_takeEntry h1, Option.bind_some, ← c2, takeAtIdx_of_takeEntry h2,
    Option.bind_some, hd 1]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [takeAtIdx_of_takeEntry h3, Option.bind_some, hd 2]
  simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h4, Option.bind_some, ← c3, takeAtIdx_of_takeEntry h5,
    Option.bind_some, hd 3]
  simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h6, Option.bind_some, hd 4]
  simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h7, Option.bind_some, hd 5]
  simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h8, Option.bind_some, hd 6]
  simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h9, Option.bind_some, hd 7]
  simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h10, Option.map_some, hes, hts]

/-- Acceptance predicate for `AlBllCllllf 224` on the pool `0, …, N - 1`. -/
def Tag224Accepts (N : ℕ) (f : Fin 8 → Fin N) (g : Fin 3 → Fin N) : Prop :=
  (tag224PoolRun (List.finRange N) f g).isSome = true

instance (N : ℕ) (f : Fin 8 → Fin N) (g : Fin 3 → Fin N) : Decidable (Tag224Accepts N f g) :=
  inferInstanceAs (Decidable ((tag224PoolRun (List.finRange N) f g).isSome = true))

/-- An accepted arrangement `(f, g)` for `AlBllCllllf 224` using disclosed openings `G` and
    disclosed tags `Tg`. -/
def IsTag224Arrangement (N : ℕ) (G Tg : Finset (Fin N)) (f : Fin 8 → Fin N) (g : Fin 3 → Fin N) :
    Prop :=
  Function.Injective f ∧ univ.image f = G ∧ Function.Injective g ∧ (∀ k, g k ∈ Tg) ∧
    Tag224Accepts N f g

open scoped Classical in
/-- Arrangement count `μ` of a disclosure `(G, Tg)` for `AlBllCllllf 224`. -/
noncomputable def tag224ArrangementCount (N : ℕ) (G Tg : Finset (Fin N)) : ℕ :=
  (univ.filter fun p : (Fin 8 → Fin N) × (Fin 3 → Fin N) =>
    IsTag224Arrangement N G Tg p.1 p.2).card

open scoped Classical in
/-- The number of distinct opening orders `f` is bounded by the pair count `μ`. -/
theorem tag224OrderCount_le (N : ℕ) (G Tg : Finset (Fin N)) :
    (univ.filter fun f : Fin 8 → Fin N => ∃ g, IsTag224Arrangement N G Tg f g).card
      ≤ tag224ArrangementCount N G Tg := by
  have hsub : (univ.filter fun f : Fin 8 → Fin N => ∃ g, IsTag224Arrangement N G Tg f g) ⊆
      (univ.filter fun p : (Fin 8 → Fin N) × (Fin 3 → Fin N) =>
        IsTag224Arrangement N G Tg p.1 p.2).image Prod.fst := by
    intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    obtain ⟨g, hg⟩ := hf
    exact mem_image.mpr ⟨(f, g), mem_filter.mpr ⟨mem_univ _, hg⟩, rfl⟩
  exact (card_le_card hsub).trans card_image_le

end Tag224

/-! ### Forgery bounds for `AlBllCllllf 224` (levels 79, 87, 95 with `cap = 2`) -/

/-- Digest byte limits for `AlBllCllllf 224` levels 79, 87, 95. -/
def tag224D79 : Fin 8 → ℕ := ![56, 59, 59, 59, 59, 59, 59, 59]
def tag224D87 : Fin 8 → ℕ := ![55, 59, 59, 59, 59, 59, 59, 59]
def tag224D95 : Fin 8 → ℕ := ![54, 59, 59, 59, 59, 59, 59, 59]

set_option maxRecDepth 100000 in
/-- **Exact secp256k1 security bounds for `AlBllCllllf 224` at `μ = 2`:**
    levels 79 (`2^-79.000`), 87 (`2^-87.000`), and 95 (`2^-95.000`), certified to `0.001` bits. -/
theorem tag224_targets :
    (arrNum 2 tag224D79 ^ 1000 * 2 ^ 78999 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < arrNum 2 tag224D79 ^ 1000 * 2 ^ 79001)
    ∧ (arrNum 2 tag224D87 ^ 1000 * 2 ^ 86999 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < arrNum 2 tag224D87 ^ 1000 * 2 ^ 87001)
    ∧ (arrNum 2 tag224D95 ^ 1000 * 2 ^ 94999 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < arrNum 2 tag224D95 ^ 1000 * 2 ^ 95001) := by decide +kernel

open scoped Classical in
/-- General chained-digest bound for `AlBllCllllf 224` over any prime `q`. -/
theorem relaxed_alpha_tag224 {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {N : ℕ} (D : Fin 8 → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (s : Fin N → ZMod q) (y0 y1 : Fin 8 → Fin 256 → ZMod q) (G Tg : Finset (Fin N)) :
    (univ.filter fun z : Fin (8 + 1) → ZMod q =>
        ∃ f : Fin 8 → Fin N, ∃ g : Fin 3 → Fin N, IsTag224Arrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card
      ≤ tag224ArrangementCount N G Tg * (∏ i, 4 * Lmax (D i - 7 - derLen C.r.val)) * q
        + ∑ i : Fin 8, Nat.descFactorial 8 ((i : ℕ) + 1)
            * (∏ j : Fin 8, if j < i then 4 * Lmax (D j - 7 - derLen C.r.val) else 1)
            * excCount C (D i) * q ^ (8 - 1 - (i : ℕ)) := by
  by_cases hG : G.card = 8
  · have h1 := relaxed_alpha_assign C hq hfr hneg D hL s y0 y1 G
      (univ.filter fun f : Fin 8 → Fin N => ∃ g, IsTag224Arrangement N G Tg f g)
      (fun f hf => by
        obtain ⟨g, hinj, himg, -⟩ := (mem_filter.mp hf).2
        exact ⟨hinj, fun i => himg ▸ mem_image_of_mem _ (mem_univ i)⟩)
    rw [hG] at h1
    refine le_trans (le_trans (card_le_card ?_) h1) ?_
    · intro z hz
      rw [mem_filter] at hz ⊢
      obtain ⟨f, g, hfg, hacc⟩ := hz.2
      exact ⟨mem_univ _, f, mem_filter.mpr ⟨mem_univ _, g, hfg⟩, hacc⟩
    · have hcard : (univ.filter fun f : Fin 8 → Fin N => ∃ g, IsTag224Arrangement N G Tg f g).card ≤
          tag224ArrangementCount N G Tg := tag224OrderCount_le N G Tg
      gcongr
  · have hempty : (univ.filter fun z : Fin (8 + 1) → ZMod q =>
        ∃ f : Fin 8 → Fin N, ∃ g : Fin 3 → Fin N, IsTag224Arrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)) = ∅ := by
      refine filter_eq_empty_iff.mpr fun z _ => ?_
      rintro ⟨f, g, ⟨hinj, himg, -⟩, -⟩
      exact hG (by rw [← himg, card_image_of_injective _ hinj, card_univ, Fintype.card_fin])
    rw [hempty, card_empty]
    exact Nat.zero_le _

open scoped Classical in
/-- Parametric secp256k1 forgery bound for `AlBllCllllf 224` (parametric in `N` and `C`). -/
theorem tag224_secp {E : Type*} [AddCommGroup E] [Module (ZMod secpQ) E]
    (C : CurveData secpQ E) (hr : C.r.val = secpR) (hc : C.c = secpP - secpQ)
    {N : ℕ} (D : Fin 8 → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod secpQ) (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ)
    (G Tg : Finset (Fin N)) :
    (univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin N, ∃ g : Fin 3 → Fin N, IsTag224Arrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card
      ≤ arrNum (tag224ArrangementCount N G Tg) D := by
  have he : ∀ d : ℕ, d - 7 - 21 = d - 28 := fun d => by omega
  have hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < secpQ := by
    intro i
    rw [hr, derLen_secpR, he]
    exact two_Lmax_lt_secpQ (hD i)
  have hfr := C.fiber_r secpQ_ne_two (by rw [hc, hr]; exact secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by rw [hc, neg_r_val C hr]; exact secpR_ge.2
  have h := relaxed_alpha_tag224 C secpQ_ne_two hfr hneg D hL s y0 y1 G Tg
  simp only [hr, derLen_secpR, he, excCount_secp C hr hc] at h
  exact h

open scoped Classical in
/-- General unconditional `relaxed_alpha` bound for `AlBllCllllf 224` on secp256k1. -/
theorem tag224_secp_unconditional (D : Fin 8 → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin 113 → ZMod secpQ) (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ)
    (G Tg : Finset (Fin 113)) :
    (univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, IsTag224Arrangement 113 G Tg f g ∧
          ∀ i, RelaxedAccepts secp256k1CurveData (D i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card
      ≤ arrNum (tag224ArrangementCount 113 G Tg) D :=
  tag224_secp secp256k1CurveData secp256k1CurveData_r_val secp256k1CurveData_c D hD s y0 y1 G Tg

open scoped Classical in
private theorem tag224_forgery_lt {E : Type*} [AddCommGroup E] [Module (ZMod secpQ) E]
    (C : CurveData secpQ E) (hr : C.r.val = secpR) (hc : C.c = secpP - secpQ)
    {N : ℕ} (D : Fin 8 → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod secpQ) (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ)
    (G Tg : Finset (Fin N)) (μ : ℕ) (hA : tag224ArrangementCount N G Tg ≤ μ)
    (m b : ℕ) (hnum : arrNum μ D ^ m * 2 ^ b < (secpQ ^ 9) ^ m) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin N, ∃ g : Fin 3 → Fin N, IsTag224Arrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ m * 2 ^ b < 1 := by
  have hb : 0 < secpQ ^ 9 := pow_pos secpQ_pos _
  have e' : ((secpQ ^ 9 : ℕ) : ℚ) = (secpQ : ℚ) ^ 9 := by push_cast; rfl
  rw [← e']
  refine ratio_pow_lt_one hb (lt_of_le_of_lt ?_ hnum)
  have h1 := tag224_secp C hr hc D hD s y0 y1 G Tg
  have h2 : arrNum (tag224ArrangementCount N G Tg) D ≤ arrNum μ D := by
    unfold arrNum arrMain
    gcongr
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (h1.trans h2) m)

open scoped Classical in
/-- **Unconditional 79-bit `AlBllCllllf 224` forgery bound (`μ ≤ 2`, `α < 2^(-78.999)`).** -/
theorem tag224_forgery_79 (s : Fin 113 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 113))
    (hA : tag224ArrangementCount 113 G Tg ≤ 2) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, IsTag224Arrangement 113 G Tg f g ∧
          ∀ i, RelaxedAccepts secp256k1CurveData (tag224D79 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 78999 < 1 :=
  tag224_forgery_lt secp256k1CurveData secp256k1CurveData_r_val secp256k1CurveData_c
    tag224D79 (by decide) s y0 y1 G Tg 2 hA 1000 78999 tag224_targets.1.1

open scoped Classical in
/-- **Unconditional 87-bit `AlBllCllllf 224` forgery bound (`μ ≤ 2`, `α < 2^(-86.999)`).** -/
theorem tag224_forgery_87 (s : Fin 113 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 113))
    (hA : tag224ArrangementCount 113 G Tg ≤ 2) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, IsTag224Arrangement 113 G Tg f g ∧
          ∀ i, RelaxedAccepts secp256k1CurveData (tag224D87 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 86999 < 1 :=
  tag224_forgery_lt secp256k1CurveData secp256k1CurveData_r_val secp256k1CurveData_c
    tag224D87 (by decide) s y0 y1 G Tg 2 hA 1000 86999 tag224_targets.2.1.1

open scoped Classical in
/-- **Unconditional 95-bit `AlBllCllllf 224` forgery bound (`μ ≤ 2`, `α < 2^(-94.999)`).** -/
theorem tag224_forgery_95 (s : Fin 113 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 113))
    (hA : tag224ArrangementCount 113 G Tg ≤ 2) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, IsTag224Arrangement 113 G Tg f g ∧
          ∀ i, RelaxedAccepts secp256k1CurveData (tag224D95 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 94999 < 1 :=
  tag224_forgery_lt secp256k1CurveData secp256k1CurveData_r_val secp256k1CurveData_c
    tag224D95 (by decide) s y0 y1 G Tg 2 hA 1000 94999 tag224_targets.2.2.1

/-! ### Resource counts and concrete vectors for `AlBllCllllf 224` -/

/-- Pick-code blocks for `AlBllCllllf 224` (`N = 113`, 19 fixed depths, 61 ops, 107 bytes). -/
def tag224Blocks : List (List ℕ × ℕ) :=
  [([143, 114, 155], 9), ([114], 4), ([121, 117, 151], 9), ([117], 4), ([119], 4),
   ([131, 127, 123, 145], 10), ([123], 4), ([125], 4), ([127], 4), ([129], 4), ([131, 132], 5)]

/-- Exact resource verification for `AlBllCllllf 224`: 61 pick ops, 107 pick bytes,
    201 total ops (exact cap at `N = 113`), 2,686 script bytes, 44 witness items. -/
theorem tag224_resources :
    (tag224Blocks.map (·.1)).flatten
      = [143, 114, 155, 114, 121, 117, 151, 117, 119, 131, 127, 123, 145, 123, 125, 127, 129,
         131, 132]
    ∧ (tag224Blocks.map (·.2)).sum = 61
    ∧ (tag224Blocks.map blockBytes).sum = 107
    ∧ 61 + (113 - 11 + 1) / 2 + 8 * 11 + 1 = 201
    ∧ 113 * 21 + 107 + (113 - 11 + 1) / 2 + 8 * 15 + 35 = 2686
    ∧ 1 + 3 + 8 * 5 = 44 := by decide

/-- Concrete verified test vectors matching `p2wsh_tags.py` for `AlBllCllllf 224`. -/
def tag224Vec1 : Fin 8 → Fin 113 := ![91, 83, 89, 69, 53, 28, 57, 75]
def tag224Vec1Tags : Fin 3 → Fin 113 := ![37, 1, 43]
def tag224Vec2 : Fin 8 → Fin 113 := ![29, 110, 12, 48, 35, 58, 81, 106]
def tag224Vec2Tags : Fin 3 → Fin 113 := ![42, 95, 66]

theorem tag224_vectors :
    (tag224PoolRun (List.finRange 113) tag224Vec1 tag224Vec1Tags).map (fun r => List.ofFn r.1)
      = some [91, 83, 87, 69, 52, 28, 52, 68]
    ∧ (tag224PoolRun (List.finRange 113) tag224Vec2 tag224Vec2Tags).map (fun r => List.ofFn r.1)
      = some [30, 109, 13, 48, 35, 54, 74, 97] := by decide +kernel

/-- **Symbolic pick-code run of `AlBllCllllf 224` (`N = 113, h = 8, c = 3`)** using `MultiPins113`'s
    symbolic stack machine, verifying all 19 fixed depths, `RollShape` at every variable `OP_ROLL`,
    cleanup of 102 pool entries (`51 OP_2DROP`), and the resulting 33-item ECDSA stack. -/
def tag224SymRun : Option (TagLog × List TagItem) := do
  let s : TagLog × List TagItem := (⟨[], []⟩, tag113InitStack)
  -- pin 1 (`w_7`, `w_1`, `2`-join)
  let s ← symFetch (.num 7) false 143 s
  let s ← symFetch (.num 1) false 114 s
  let s ← symJoin 1 2 s
  let s ← symVar (.joined 1) s
  let s ← symFetch (.tag 1) false 155 s
  let s ← symDigest s
  -- position 1
  let s ← symLookup 1 114 s
  -- pin 2 (`w_3`, `w_2`, `2`-join)
  let s ← symFetch (.num 3) false 121 s
  let s ← symFetch (.num 2) false 117 s
  let s ← symJoin 2 2 s
  let s ← symVar (.joined 2) s
  let s ← symFetch (.tag 2) false 151 s
  let s ← symDigest s
  -- positions 2, 3
  let s ← symLookup 2 117 s
  let s ← symLookup 3 119 s
  -- pin 3 (`w_6`, `w_5`, `w_4`, `4`-join)
  let s ← symFetch (.num 6) false 131 s
  let s ← symFetch (.num 5) false 127 s
  let s ← symFetch (.num 4) false 123 s
  let s ← symJoin 3 3 s
  let s ← symVar (.joined 3) s
  let s ← symFetch (.tag 3) false 145 s
  let s ← symDigest s
  -- positions 4 to 7
  let s ← symLookup 4 123 s
  let s ← symLookup 5 125 s
  let s ← symLookup 6 127 s
  let s ← symLookup 7 129 s
  -- position 8 (free lookup)
  let s ← symFetch (.num 8) false 131 s
  let s ← symLookup 8 132 s
  -- 51 OP_2DROP
  if (s.2.take 102).all (· == .pool) ∧ 102 ≤ s.2.length then some (s.1, s.2.drop 102) else none

/-- The 19 fixed fetches of `AlBllCllllf 224` as `(d, t, n, P)`. -/
def tag224Fetches : List (ℕ × ℕ × ℕ × ℕ) :=
  [(143, 0, 0, 113), (114, 1, 1, 113), (155, 3, 2, 112), (114, 2, 1, 111), (121, 1, 1, 111),
   (117, 2, 2, 111), (151, 4, 3, 110), (117, 3, 2, 109), (119, 2, 1, 108), (131, 1, 1, 108),
   (127, 2, 2, 108), (123, 3, 3, 108), (145, 5, 4, 107), (123, 4, 3, 106), (125, 3, 2, 105),
   (127, 2, 1, 104), (129, 1, 0, 103), (131, 0, 0, 103), (132, 1, 0, 102)]

theorem tag224_symbolic_depths :
    (tag224SymRun.map fun r => r.1.fetches) = some tag224Fetches
    ∧ (tag224SymRun.map fun r => r.1.rolls.map fun st => (aboveOf st).length)
        = some [2, 1, 3, 2, 1, 4, 3, 2, 1, 0, 0]
    ∧ (tag224SymRun.map fun r => r.1.rolls.map fun st => st.count .pool)
        = some [113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103]
    ∧ (tag224SymRun.map Prod.snd) = some tag113EcdsaStack := by decide +kernel

theorem tag224_rolls_shape :
    ∃ r, tag224SymRun = some r ∧ ∀ st ∈ r.1.rolls, RollShape st := by
  refine ⟨_, Option.get_mem (by decide +kernel : tag224SymRun.isSome), ?_⟩
  decide +kernel

theorem tag224_stack_soundness_arith :
    tag224Fetches.length = 19
    ∧ tag224Fetches.all (fun f => decide (f.2.2.2 + f.2.1 ≤ f.1)) = true
    ∧ tag224Fetches.all (fun f => decide (113 + f.2.2.1 ≤ f.1)) = true
    ∧ tag224Fetches.all (fun f => decide (f.1 ≤ 155)) = true
    ∧ (tag224Fetches.filter (fun f => decide (128 ≤ f.1))).length = 8
    ∧ 113 - 11 = 102 ∧ 2 * 51 = 102
    ∧ (∀ w0 : ℕ, w0 - (5 * 8 + 3) = 1 ↔ w0 = 44) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num,
    fun w0 => by omega⟩

/-! ### Layout 2: `AllBlClllllf` / `424` (`N = 82, h = 9, c = 3, cap = 4`, levels 77, 85, 93) -/

section Tag424

variable {α : Type*} [DecidableEq α]

/-- `u_ℓ` above-pool counts for `AllBlClllllf 424`: `[2, 1, 2, 4, 3, 2, 1, 0, 0]`. -/
def tag424Above : Fin 9 → ℕ := ![2, 1, 2, 4, 3, 2, 1, 0, 0]

/-- Pool depth `j_ℓ = w_ℓ - u_ℓ` for `AllBlClllllf 424`. -/
def tag424Depth (w : Fin 9 → ℕ) (ℓ : Fin 9) : ℤ := (w ℓ : ℤ) - tag424Above ℓ

/-- Pin 1 (`A`, join `'4'`, positions `{7, 1, 0}`, `above = 3`): `(w_7 - w_1 + w_0) - 3`. -/
def tag424Join1 (w : Fin 9 → ℕ) : ℤ := ((w 7 : ℤ) - w 1 + w 0) - 3

/-- Pin 2 (`B`, join `'2'`, positions `{6, 2}`, `above = 3`): `|w_6 - w_2| - 3`. -/
def tag424Join2 (w : Fin 9 → ℕ) : ℤ := (((w 6 : ℤ) - w 2).natAbs : ℤ) - 3

/-- Pin 3 (`C`, join `'4'`, positions `{5, 4, 3}`, `above = 5`): `(w_5 - w_4 + w_3) - 5`. -/
def tag424Join3 (w : Fin 9 → ℕ) : ℤ := ((w 5 : ℤ) - w 4 + w 3) - 5

/-- Witness numbers `w_ℓ = j_ℓ + u_ℓ` for `AllBlClllllf 424`. -/
def tag424Numbers (j : Fin 9 → ℕ) : Fin 9 → ℕ := fun ℓ => j ℓ + tag424Above ℓ

/-- Pool rule as a check for `AllBlClllllf 424` (`T0, l0, l1, T1, l2, T2, l3, l4, l5, l6, l7, f8`). -/
def tag424PoolRun (pool : List α) (es : Fin 9 → α) (ts : Fin 3 → α) :
    Option ((Fin 9 → ℕ) × List α) :=
  (takeEntry pool (ts 0)).bind fun rt0 =>
  (takeEntry rt0.2 (es 0)).bind fun r0 =>
  (takeEntry r0.2 (es 1)).bind fun r1 =>
  (takeEntry r1.2 (ts 1)).bind fun rt1 =>
  (takeEntry rt1.2 (es 2)).bind fun r2 =>
  (takeEntry r2.2 (ts 2)).bind fun rt2 =>
  (takeEntry rt2.2 (es 3)).bind fun r3 =>
  (takeEntry r3.2 (es 4)).bind fun r4 =>
  (takeEntry r4.2 (es 5)).bind fun r5 =>
  (takeEntry r5.2 (es 6)).bind fun r6 =>
  (takeEntry r6.2 (es 7)).bind fun r7 =>
  (takeEntry r7.2 (es 8)).bind fun r8 =>
  let w := tag424Numbers ![r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1, r8.1]
  if (rt0.1 : ℤ) = tag424Join1 w ∧ (rt1.1 : ℤ) = tag424Join2 w ∧ (rt2.1 : ℤ) = tag424Join3 w then
    some (w, r8.2)
  else none

/-- Depth-driven pool rule of the `AllBlClllllf 424` script. -/
def tag424PoolRunDepth (pool : List α) (w : Fin 9 → ℕ) :
    Option ((Fin 9 → α) × (Fin 3 → α) × List α) :=
  (takeAtIdx pool (tag424Join1 w)).bind fun rt0 =>
  (takeAtIdx rt0.2 (tag424Depth w 0)).bind fun r0 =>
  (takeAtIdx r0.2 (tag424Depth w 1)).bind fun r1 =>
  (takeAtIdx r1.2 (tag424Join2 w)).bind fun rt1 =>
  (takeAtIdx rt1.2 (tag424Depth w 2)).bind fun r2 =>
  (takeAtIdx r2.2 (tag424Join3 w)).bind fun rt2 =>
  (takeAtIdx rt2.2 (tag424Depth w 3)).bind fun r3 =>
  (takeAtIdx r3.2 (tag424Depth w 4)).bind fun r4 =>
  (takeAtIdx r4.2 (tag424Depth w 5)).bind fun r5 =>
  (takeAtIdx r5.2 (tag424Depth w 6)).bind fun r6 =>
  (takeAtIdx r6.2 (tag424Depth w 7)).bind fun r7 =>
  (takeAtIdx r7.2 (tag424Depth w 8)).map fun r8 =>
  (![r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1, r8.1], ![rt0.1, rt1.1, rt2.1], r8.2)

theorem tag424PoolRun_eq_some_iff {pool : List α} {es : Fin 9 → α} {ts : Fin 3 → α}
    {w : Fin 9 → ℕ} {rest : List α} :
    tag424PoolRun pool es ts = some (w, rest) ↔
      ∃ p0 rt0 j0 p1 j1 p2 p3 rt1 j2 p4 p5 rt2 j3 p6 j4 p7 j5 p8 j6 p9 j7 p10 j8,
        takeEntry pool (ts 0) = some (p0, rt0) ∧
        takeEntry rt0 (es 0) = some (j0, p1) ∧
        takeEntry p1 (es 1) = some (j1, p2) ∧
        takeEntry p2 (ts 1) = some (p3, rt1) ∧
        takeEntry rt1 (es 2) = some (j2, p4) ∧
        takeEntry p4 (ts 2) = some (p5, rt2) ∧
        takeEntry rt2 (es 3) = some (j3, p6) ∧
        takeEntry p6 (es 4) = some (j4, p7) ∧
        takeEntry p7 (es 5) = some (j5, p8) ∧
        takeEntry p8 (es 6) = some (j6, p9) ∧
        takeEntry p9 (es 7) = some (j7, p10) ∧
        takeEntry p10 (es 8) = some (j8, rest) ∧
        w = tag424Numbers ![j0, j1, j2, j3, j4, j5, j6, j7, j8] ∧
        (p0 : ℤ) = tag424Join1 w ∧ (p3 : ℤ) = tag424Join2 w ∧ (p5 : ℤ) = tag424Join3 w := by
  unfold tag424PoolRun
  constructor
  · intro h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨p0, rt0⟩, h0, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨j0, p1⟩, h1, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨j1, p2⟩, h2, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨p3, rt1⟩, h3, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨j2, p4⟩, h4, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨p5, rt2⟩, h5, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨j3, p6⟩, h6, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨j4, p7⟩, h7, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨j5, p8⟩, h8, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨j6, p9⟩, h9, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨j7, p10⟩, h10, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨j8, r⟩, h11, hite⟩
    dsimp only at hite
    split_ifs at hite with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hite
    obtain ⟨rfl, rfl⟩ := hite
    exact ⟨p0, rt0, j0, p1, j1, p2, p3, rt1, j2, p4, p5, rt2, j3, p6, j4, p7, j5, p8, j6, p9,
      j7, p10, j8, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, rfl, hc.1, hc.2.1, hc.2.2⟩
  · rintro ⟨p0, rt0, j0, p1, j1, p2, p3, rt1, j2, p4, p5, rt2, j3, p6, j4, p7, j5, p8, j6, p9,
      j7, p10, j8, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, rfl, c1, c2, c3⟩
    rw [h0, Option.bind_some, h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some,
      h4, Option.bind_some, h5, Option.bind_some, h6, Option.bind_some, h7, Option.bind_some,
      h8, Option.bind_some, h9, Option.bind_some, h10, Option.bind_some, h11, Option.bind_some]
    dsimp only
    simp [c1, c2, c3]

/-- Permutation invariant of `tag424PoolRun`: the 9 opened entries, 3 tags, and surviving pool
    permute the original pool. -/
theorem tag424PoolRun_perm {pool : List α} {es : Fin 9 → α} {ts : Fin 3 → α}
    {w : Fin 9 → ℕ} {rest : List α} (h : tag424PoolRun pool es ts = some (w, rest)) :
    (List.ofFn es ++ List.ofFn ts ++ rest).Perm pool := by
  obtain ⟨p0, rt0, j0, p1, j1, p2, p3, rt1, j2, p4, p5, rt2, j3, p6, j4, p7, j5, p8, j6, p9,
    j7, p10, j8, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, -, -, -⟩ :=
    tag424PoolRun_eq_some_iff.mp h
  have s0 := takeEntry_perm h0
  have s1 := takeEntry_perm h1
  have s2 := takeEntry_perm h2
  have s3 := takeEntry_perm h3
  have s4 := takeEntry_perm h4
  have s5 := takeEntry_perm h5
  have s6 := takeEntry_perm h6
  have s7 := takeEntry_perm h7
  have s8 := takeEntry_perm h8
  have s9 := takeEntry_perm h9
  have s10 := takeEntry_perm h10
  have s11 := takeEntry_perm h11
  have hchain : (ts 0 :: es 0 :: es 1 :: ts 1 :: es 2 :: ts 2 :: es 3 :: es 4 :: es 5 :: es 6 ::
      es 7 :: es 8 :: rest).Perm pool :=
    (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
        (List.Perm.cons _ s11))))))))))).trans
    ((List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
        s10)))))))))).trans
    ((List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ s9))))))))).trans
    ((List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ s8)))))))).trans
    ((List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
      (List.Perm.cons _ (List.Perm.cons _ s7))))))).trans
    ((List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
      (List.Perm.cons _ s6)))))).trans
    ((List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
      s5))))).trans
    ((List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ s4)))).trans
    ((List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ s3))).trans
    ((List.Perm.cons _ (List.Perm.cons _ s2)).trans
    ((List.Perm.cons _ s1).trans s0))))))))))
  refine List.Perm.trans ?_ hchain
  have he : List.ofFn es = [es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7, es 8] := by
    simp [List.ofFn_succ]
  have ht : List.ofFn ts = [ts 0, ts 1, ts 2] := by simp [List.ofFn_succ]
  rw [he, ht]
  simp only [List.cons_append, List.nil_append]
  have hmove0 : (es 0 :: es 1 :: es 2 :: es 3 :: es 4 :: es 5 :: es 6 :: es 7 :: es 8 ::
      ts 0 :: ts 1 :: ts 2 :: rest).Perm
      (ts 0 :: es 0 :: es 1 :: es 2 :: es 3 :: es 4 :: es 5 :: es 6 :: es 7 :: es 8 ::
      ts 1 :: ts 2 :: rest) :=
    List.perm_middle (l₁ := [es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7, es 8])
  refine hmove0.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_)))
  have hmove1 : (es 2 :: es 3 :: es 4 :: es 5 :: es 6 :: es 7 :: es 8 ::
      ts 1 :: ts 2 :: rest).Perm
      (ts 1 :: es 2 :: es 3 :: es 4 :: es 5 :: es 6 :: es 7 :: es 8 :: ts 2 :: rest) :=
    List.perm_middle (l₁ := [es 2, es 3, es 4, es 5, es 6, es 7, es 8])
  refine hmove1.trans (List.Perm.cons _ (List.Perm.cons _ ?_))
  exact List.perm_middle (l₁ := [es 3, es 4, es 5, es 6, es 7, es 8])

theorem tag424PoolRun_length {pool : List α} {es : Fin 9 → α} {ts : Fin 3 → α}
    {w : Fin 9 → ℕ} {rest : List α} (h : tag424PoolRun pool es ts = some (w, rest)) :
    rest.length = pool.length - 12 := by
  have hlen := (tag424PoolRun_perm h).length_eq
  simp only [List.length_append, List.length_ofFn] at hlen
  omega

/-- Forward equivalence for `AllBlClllllf 424`. -/
theorem tag424PoolRun_of_depth {pool : List α} (hnd : pool.Nodup) {w : Fin 9 → ℕ}
    {es : Fin 9 → α} {ts : Fin 3 → α} {rest : List α}
    (h : tag424PoolRunDepth pool w = some (es, ts, rest)) :
    tag424PoolRun pool es ts = some (w, rest) := by
  unfold tag424PoolRunDepth at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t0, p1⟩, ht0, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨e0, p2⟩, h0, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨e1, p3⟩, h1, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t1, p4⟩, ht1, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨e2, p5⟩, h2, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t2, p6⟩, ht2, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨e3, p7⟩, h3, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨e4, p8⟩, h4, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨e5, p9⟩, h5, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨e6, p10⟩, h6, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨e7, p11⟩, h7, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨⟨e8, r⟩, h8, hres⟩
  simp only [Prod.mk.injEq] at hres
  obtain ⟨rfl, rfl, rfl⟩ := hres
  obtain ⟨n0, k0, d0⟩ := takeEntry_of_takeAtIdx hnd ht0
  obtain ⟨n1, k1, d1⟩ := takeEntry_of_takeAtIdx d0 h0
  obtain ⟨n2, k2, d2⟩ := takeEntry_of_takeAtIdx d1 h1
  obtain ⟨n3, k3, d3⟩ := takeEntry_of_takeAtIdx d2 ht1
  obtain ⟨n4, k4, d4⟩ := takeEntry_of_takeAtIdx d3 h2
  obtain ⟨n5, k5, d5⟩ := takeEntry_of_takeAtIdx d4 ht2
  obtain ⟨n6, k6, d6⟩ := takeEntry_of_takeAtIdx d5 h3
  obtain ⟨n7, k7, d7⟩ := takeEntry_of_takeAtIdx d6 h4
  obtain ⟨n8, k8, d8⟩ := takeEntry_of_takeAtIdx d7 h5
  obtain ⟨n9, k9, d9⟩ := takeEntry_of_takeAtIdx d8 h6
  obtain ⟨n10, k10, d10⟩ := takeEntry_of_takeAtIdx d9 h7
  obtain ⟨n11, k11, -⟩ := takeEntry_of_takeAtIdx d10 h8
  have hw : tag424Numbers ![(tag424Depth w 0).toNat, (tag424Depth w 1).toNat,
      (tag424Depth w 2).toNat, (tag424Depth w 3).toNat, (tag424Depth w 4).toNat,
      (tag424Depth w 5).toNat, (tag424Depth w 6).toNat, (tag424Depth w 7).toNat,
      (tag424Depth w 8).toNat] = w := by
    have hge : ∀ ℓ : Fin 9, 0 ≤ tag424Depth w ℓ := by
      intro ℓ; fin_cases ℓ
      · exact n1
      · exact n2
      · exact n4
      · exact n6
      · exact n7
      · exact n8
      · exact n9
      · exact n10
      · exact n11
    funext ℓ
    unfold tag424Numbers
    have heq : (![(tag424Depth w 0).toNat, (tag424Depth w 1).toNat,
        (tag424Depth w 2).toNat, (tag424Depth w 3).toNat, (tag424Depth w 4).toNat,
        (tag424Depth w 5).toNat, (tag424Depth w 6).toNat, (tag424Depth w 7).toNat,
        (tag424Depth w 8).toNat] ℓ) = (tag424Depth w ℓ).toNat := by
      fin_cases ℓ <;> rfl
    rw [heq]
    have hnn := hge ℓ
    unfold tag424Depth at hnn ⊢
    omega
  refine tag424PoolRun_eq_some_iff.mpr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, hw.symm, ?_, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg n0]
  · rw [Int.toNat_of_nonneg n3]
  · rw [Int.toNat_of_nonneg n5]

/-- Converse equivalence for `AllBlClllllf 424`. -/
theorem tag424PoolRunDepth_of_tag424PoolRun {pool : List α} {es : Fin 9 → α} {ts : Fin 3 → α}
    {w : Fin 9 → ℕ} {rest : List α} (h : tag424PoolRun pool es ts = some (w, rest)) :
    tag424PoolRunDepth pool w = some (es, ts, rest) := by
  obtain ⟨p0, rt0, j0, p1, j1, p2, p3, rt1, j2, p4, p5, rt2, j3, p6, j4, p7, j5, p8, j6, p9,
    j7, p10, j8, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, rfl, c1, c2, c3⟩ :=
    tag424PoolRun_eq_some_iff.mp h
  have hd : ∀ ℓ : Fin 9, tag424Depth (tag424Numbers ![j0, j1, j2, j3, j4, j5, j6, j7, j8]) ℓ
      = ((![j0, j1, j2, j3, j4, j5, j6, j7, j8] ℓ : ℕ) : ℤ) := by
    intro ℓ; simp [tag424Depth, tag424Numbers]
  have hes : ![es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7, es 8] = es := by
    funext i; fin_cases i <;> rfl
  have hts : ![ts 0, ts 1, ts 2] = ts := by
    funext i; fin_cases i <;> rfl
  unfold tag424PoolRunDepth
  rw [← c1, takeAtIdx_of_takeEntry h0, Option.bind_some, hd 0]
  simp only [Matrix.cons_val_zero]
  rw [takeAtIdx_of_takeEntry h1, Option.bind_some, hd 1]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [takeAtIdx_of_takeEntry h2, Option.bind_some, ← c2, takeAtIdx_of_takeEntry h3,
    Option.bind_some, hd 2]
  simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h4, Option.bind_some, ← c3, takeAtIdx_of_takeEntry h5,
    Option.bind_some, hd 3]
  simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h6, Option.bind_some, hd 4]
  simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h7, Option.bind_some, hd 5]
  simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h8, Option.bind_some, hd 6]
  simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h9, Option.bind_some, hd 7]
  simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h10, Option.bind_some, hd 8]
  simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h11, Option.map_some, hes, hts]

def Tag424Accepts (N : ℕ) (f : Fin 9 → Fin N) (g : Fin 3 → Fin N) : Prop :=
  (tag424PoolRun (List.finRange N) f g).isSome = true

instance (N : ℕ) (f : Fin 9 → Fin N) (g : Fin 3 → Fin N) : Decidable (Tag424Accepts N f g) :=
  inferInstanceAs (Decidable ((tag424PoolRun (List.finRange N) f g).isSome = true))

def IsTag424Arrangement (N : ℕ) (G Tg : Finset (Fin N)) (f : Fin 9 → Fin N) (g : Fin 3 → Fin N) :
    Prop :=
  Function.Injective f ∧ univ.image f = G ∧ Function.Injective g ∧ (∀ k, g k ∈ Tg) ∧
    Tag424Accepts N f g

open scoped Classical in
noncomputable def tag424ArrangementCount (N : ℕ) (G Tg : Finset (Fin N)) : ℕ :=
  (univ.filter fun p : (Fin 9 → Fin N) × (Fin 3 → Fin N) =>
    IsTag424Arrangement N G Tg p.1 p.2).card

open scoped Classical in
theorem tag424OrderCount_le (N : ℕ) (G Tg : Finset (Fin N)) :
    (univ.filter fun f : Fin 9 → Fin N => ∃ g, IsTag424Arrangement N G Tg f g).card
      ≤ tag424ArrangementCount N G Tg := by
  have hsub : (univ.filter fun f : Fin 9 → Fin N => ∃ g, IsTag424Arrangement N G Tg f g) ⊆
      (univ.filter fun p : (Fin 9 → Fin N) × (Fin 3 → Fin N) =>
        IsTag424Arrangement N G Tg p.1 p.2).image Prod.fst := by
    intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    obtain ⟨g, hg⟩ := hf
    exact mem_image.mpr ⟨(f, g), mem_filter.mpr ⟨mem_univ _, hg⟩, rfl⟩
  exact (card_le_card hsub).trans card_image_le

end Tag424

/-! ### Forgery bounds, packing, and resources for `AllBlClllllf 424` (levels 77, 85, 93, `cap = 4`) -/

def tag424D77 : Fin 9 → ℕ := ![57, 59, 59, 59, 59, 59, 59, 59, 59]
def tag424D85 : Fin 9 → ℕ := ![56, 59, 59, 59, 59, 59, 59, 59, 59]
def tag424D93 : Fin 9 → ℕ := ![55, 59, 59, 59, 59, 59, 59, 59, 59]

set_option maxRecDepth 100000 in
/-- **Exact secp256k1 security bounds for `AllBlClllllf 424` at `μ = 4`:**
    levels 77 (`2^-77.000`), 85 (`2^-85.000`), and 93 (`2^-93.000`), certified to `0.001` bits. -/
theorem tag424_targets :
    (arrNum 4 tag424D77 ^ 1000 * 2 ^ 76999 < (secpQ ^ 10) ^ 1000
      ∧ (secpQ ^ 10) ^ 1000 < arrNum 4 tag424D77 ^ 1000 * 2 ^ 77001)
    ∧ (arrNum 4 tag424D85 ^ 1000 * 2 ^ 84999 < (secpQ ^ 10) ^ 1000
      ∧ (secpQ ^ 10) ^ 1000 < arrNum 4 tag424D85 ^ 1000 * 2 ^ 85001)
    ∧ (arrNum 4 tag424D93 ^ 1000 * 2 ^ 92999 < (secpQ ^ 10) ^ 1000
      ∧ (secpQ ^ 10) ^ 1000 < arrNum 4 tag424D93 ^ 1000 * 2 ^ 93001) := by decide +kernel

open scoped Classical in
/-- General chained-digest bound for `AllBlClllllf 424` over any prime `q`. -/
theorem relaxed_alpha_tag424 {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {N : ℕ} (D : Fin 9 → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (s : Fin N → ZMod q) (y0 y1 : Fin 9 → Fin 256 → ZMod q) (G Tg : Finset (Fin N)) :
    (univ.filter fun z : Fin (9 + 1) → ZMod q =>
        ∃ f : Fin 9 → Fin N, ∃ g : Fin 3 → Fin N, IsTag424Arrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card
      ≤ tag424ArrangementCount N G Tg * (∏ i, 4 * Lmax (D i - 7 - derLen C.r.val)) * q
        + ∑ i : Fin 9, Nat.descFactorial 9 ((i : ℕ) + 1)
            * (∏ j : Fin 9, if j < i then 4 * Lmax (D j - 7 - derLen C.r.val) else 1)
            * excCount C (D i) * q ^ (9 - 1 - (i : ℕ)) := by
  by_cases hG : G.card = 9
  · have h1 := relaxed_alpha_assign C hq hfr hneg D hL s y0 y1 G
      (univ.filter fun f : Fin 9 → Fin N => ∃ g, IsTag424Arrangement N G Tg f g)
      (fun f hf => by
        obtain ⟨g, hinj, himg, -⟩ := (mem_filter.mp hf).2
        exact ⟨hinj, fun i => himg ▸ mem_image_of_mem _ (mem_univ i)⟩)
    rw [hG] at h1
    refine le_trans (le_trans (card_le_card ?_) h1) ?_
    · intro z hz
      rw [mem_filter] at hz ⊢
      obtain ⟨f, g, hfg, hacc⟩ := hz.2
      exact ⟨mem_univ _, f, mem_filter.mpr ⟨mem_univ _, g, hfg⟩, hacc⟩
    · have hcard : (univ.filter fun f : Fin 9 → Fin N => ∃ g, IsTag424Arrangement N G Tg f g).card ≤
          tag424ArrangementCount N G Tg := tag424OrderCount_le N G Tg
      gcongr
  · have hempty : (univ.filter fun z : Fin (9 + 1) → ZMod q =>
        ∃ f : Fin 9 → Fin N, ∃ g : Fin 3 → Fin N, IsTag424Arrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)) = ∅ := by
      refine filter_eq_empty_iff.mpr fun z _ => ?_
      rintro ⟨f, g, ⟨hinj, himg, -⟩, -⟩
      exact hG (by rw [← himg, card_image_of_injective _ hinj, card_univ, Fintype.card_fin])
    rw [hempty, card_empty]
    exact Nat.zero_le _

open scoped Classical in
/-- Parametric secp256k1 forgery bound for `AllBlClllllf 424` (parametric in `N` and `C`). -/
theorem tag424_secp {E : Type*} [AddCommGroup E] [Module (ZMod secpQ) E]
    (C : CurveData secpQ E) (hr : C.r.val = secpR) (hc : C.c = secpP - secpQ)
    {N : ℕ} (D : Fin 9 → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod secpQ) (y0 y1 : Fin 9 → Fin 256 → ZMod secpQ)
    (G Tg : Finset (Fin N)) :
    (univ.filter fun z : Fin (9 + 1) → ZMod secpQ =>
        ∃ f : Fin 9 → Fin N, ∃ g : Fin 3 → Fin N, IsTag424Arrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card
      ≤ arrNum (tag424ArrangementCount N G Tg) D := by
  have he : ∀ d : ℕ, d - 7 - 21 = d - 28 := fun d => by omega
  have hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < secpQ := by
    intro i
    rw [hr, derLen_secpR, he]
    exact two_Lmax_lt_secpQ (hD i)
  have hfr := C.fiber_r secpQ_ne_two (by rw [hc, hr]; exact secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by rw [hc, neg_r_val C hr]; exact secpR_ge.2
  have h := relaxed_alpha_tag424 C secpQ_ne_two hfr hneg D hL s y0 y1 G Tg
  simp only [hr, derLen_secpR, he, excCount_secp C hr hc] at h
  exact h

open scoped Classical in
/-- General unconditional `relaxed_alpha` bound for `AllBlClllllf 424` on secp256k1. -/
theorem tag424_secp_unconditional (D : Fin 9 → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin 82 → ZMod secpQ) (y0 y1 : Fin 9 → Fin 256 → ZMod secpQ)
    (G Tg : Finset (Fin 82)) :
    (univ.filter fun z : Fin (9 + 1) → ZMod secpQ =>
        ∃ f : Fin 9 → Fin 82, ∃ g : Fin 3 → Fin 82, IsTag424Arrangement 82 G Tg f g ∧
          ∀ i, RelaxedAccepts secp256k1CurveData (D i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card
      ≤ arrNum (tag424ArrangementCount 82 G Tg) D :=
  tag424_secp secp256k1CurveData secp256k1CurveData_r_val secp256k1CurveData_c D hD s y0 y1 G Tg

open scoped Classical in
private theorem tag424_forgery_lt {E : Type*} [AddCommGroup E] [Module (ZMod secpQ) E]
    (C : CurveData secpQ E) (hr : C.r.val = secpR) (hc : C.c = secpP - secpQ)
    {N : ℕ} (D : Fin 9 → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod secpQ) (y0 y1 : Fin 9 → Fin 256 → ZMod secpQ)
    (G Tg : Finset (Fin N)) (μ : ℕ) (hA : tag424ArrangementCount N G Tg ≤ μ)
    (m b : ℕ) (hnum : arrNum μ D ^ m * 2 ^ b < (secpQ ^ 10) ^ m) :
    (((univ.filter fun z : Fin (9 + 1) → ZMod secpQ =>
        ∃ f : Fin 9 → Fin N, ∃ g : Fin 3 → Fin N, IsTag424Arrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 10) ^ m * 2 ^ b < 1 := by
  have hb : 0 < secpQ ^ 10 := pow_pos secpQ_pos _
  have e' : ((secpQ ^ 10 : ℕ) : ℚ) = (secpQ : ℚ) ^ 10 := by push_cast; rfl
  rw [← e']
  refine ratio_pow_lt_one hb (lt_of_le_of_lt ?_ hnum)
  have h1 := tag424_secp C hr hc D hD s y0 y1 G Tg
  have h2 : arrNum (tag424ArrangementCount N G Tg) D ≤ arrNum μ D := by
    unfold arrNum arrMain
    gcongr
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (h1.trans h2) m)

open scoped Classical in
/-- **Unconditional 77-bit `AllBlClllllf 424` forgery bound (`μ ≤ 4`, `α < 2^(-76.999)`).** -/
theorem tag424_forgery_77 (s : Fin 82 → ZMod secpQ)
    (y0 y1 : Fin 9 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 82))
    (hA : tag424ArrangementCount 82 G Tg ≤ 4) :
    (((univ.filter fun z : Fin (9 + 1) → ZMod secpQ =>
        ∃ f : Fin 9 → Fin 82, ∃ g : Fin 3 → Fin 82, IsTag424Arrangement 82 G Tg f g ∧
          ∀ i, RelaxedAccepts secp256k1CurveData (tag424D77 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 76999 < 1 :=
  tag424_forgery_lt secp256k1CurveData secp256k1CurveData_r_val secp256k1CurveData_c
    tag424D77 (by decide) s y0 y1 G Tg 4 hA 1000 76999 tag424_targets.1.1

open scoped Classical in
/-- **Unconditional 85-bit `AllBlClllllf 424` forgery bound (`μ ≤ 4`, `α < 2^(-84.999)`).** -/
theorem tag424_forgery_85 (s : Fin 82 → ZMod secpQ)
    (y0 y1 : Fin 9 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 82))
    (hA : tag424ArrangementCount 82 G Tg ≤ 4) :
    (((univ.filter fun z : Fin (9 + 1) → ZMod secpQ =>
        ∃ f : Fin 9 → Fin 82, ∃ g : Fin 3 → Fin 82, IsTag424Arrangement 82 G Tg f g ∧
          ∀ i, RelaxedAccepts secp256k1CurveData (tag424D85 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 84999 < 1 :=
  tag424_forgery_lt secp256k1CurveData secp256k1CurveData_r_val secp256k1CurveData_c
    tag424D85 (by decide) s y0 y1 G Tg 4 hA 1000 84999 tag424_targets.2.1.1

open scoped Classical in
/-- **Unconditional 93-bit `AllBlClllllf 424` forgery bound (`μ ≤ 4`, `α < 2^(-92.999)`).** -/
theorem tag424_forgery_93 (s : Fin 82 → ZMod secpQ)
    (y0 y1 : Fin 9 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 82))
    (hA : tag424ArrangementCount 82 G Tg ≤ 4) :
    (((univ.filter fun z : Fin (9 + 1) → ZMod secpQ =>
        ∃ f : Fin 9 → Fin 82, ∃ g : Fin 3 → Fin 82, IsTag424Arrangement 82 G Tg f g ∧
          ∀ i, RelaxedAccepts secp256k1CurveData (tag424D93 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 92999 < 1 :=
  tag424_forgery_lt secp256k1CurveData secp256k1CurveData_r_val secp256k1CurveData_c
    tag424D93 (by decide) s y0 y1 G Tg 4 hA 1000 92999 tag424_targets.2.2.1

/-- Packing condition `4 * 82 * (Lmax 31 + 1) < secpQ` for `N = 82`. -/
theorem tag424_packing_condition : 4 * 82 * (Lmax 31 + 1) < secpQ := by decide +kernel

/-- `(82)_9` falling factorial and raw nonce counts before `p_tot`. -/
def tag424RawThetaNum (D : Fin 9 → ℕ) : ℕ :=
  Nat.descFactorial 82 9 * ∏ i, 4 * (Lmax (D i - 28) - Lmax (D i - 29))

set_option maxRecDepth 100000 in
theorem tag424_raw_nonce_counts :
    (tag424RawThetaNum tag424D77 ^ 1000 * 2 ^ 22489 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < tag424RawThetaNum tag424D77 ^ 1000 * 2 ^ 22490)
    ∧ (tag424RawThetaNum tag424D85 ^ 1000 * 2 ^ 30489 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < tag424RawThetaNum tag424D85 ^ 1000 * 2 ^ 30490)
    ∧ (tag424RawThetaNum tag424D93 ^ 1000 * 2 ^ 38489 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < tag424RawThetaNum tag424D93 ^ 1000 * 2 ^ 38490) := by
  decide +kernel

/-- Pick-code blocks for `AllBlClllllf 424` (`N = 82`, 21 fixed depths, 66 ops, 109 bytes). -/
def tag424Blocks : List (List ℕ × ℕ) :=
  [([117, 88, 84, 129], 10), ([84], 4), ([86], 4), ([108, 89, 123], 9), ([89], 4),
   ([101, 97, 93, 119], 10), ([93], 4), ([95], 4), ([97], 4), ([99], 4), ([101], 4),
   ([103, 104], 5)]

/-- Total counted operations of `AllBlClllllf 424` as a function of `N`. -/
def tag424Ops (N : ℕ) : ℕ := 66 + (N - 12 + 1) / 2 + 9 * 11 + 1

/-- Exact resource verification for `AllBlClllllf 424`: 66 pick ops, 109 pick bytes,
    35 `OP_2DROP`s, 201 total ops (exact cap at `N = 82`), 2,036 script bytes, 49 witness items. -/
theorem tag424_resources :
    (tag424Blocks.map (·.1)).flatten
      = [117, 88, 84, 129, 84, 86, 108, 89, 123, 89, 101, 97, 93, 119, 93, 95, 97, 99, 101,
         103, 104]
    ∧ (tag424Blocks.map (·.2)).sum = 66
    ∧ (tag424Blocks.map blockBytes).sum = 109
    ∧ tag424Ops 82 = 201
    ∧ 82 * 21 + 109 + (82 - 12 + 1) / 2 + 9 * 15 + 35 = 2036
    ∧ 1 + 3 + 9 * 5 = 49 := by decide

/-- `N = 82` is the largest pool within Bitcoin's 201-op limit for `AllBlClllllf 424`. -/
theorem tag424_max_commitments (N : ℕ) (hN : 12 ≤ N) :
    (tag424Ops N ≤ 201 ↔ N ≤ 82) ∧ tag424Ops 82 = 201 := by
  unfold tag424Ops
  omega

/-- Concrete verified test vectors matching `p2wsh_tags.py` for `AllBlClllllf 424`. -/
def tag424Vec1 : Fin 9 → Fin 82 := ![21, 33, 67, 77, 54, 27, 69, 25, 39]
def tag424Vec1Tags : Fin 3 → Fin 82 := ![9, 0, 48]
def tag424Vec2 : Fin 9 → Fin 82 := ![81, 46, 20, 47, 45, 26, 34, 9, 21]
def tag424Vec2Tags : Fin 3 → Fin 82 := ![41, 7, 24]

theorem tag424_vectors :
    (tag424PoolRun (List.finRange 82) tag424Vec1 tag424Vec1Tags).map (fun r => List.ofFn r.1)
      = some [22, 32, 65, 75, 52, 26, 62, 22, 33]
    ∧ (tag424PoolRun (List.finRange 82) tag424Vec2 tag424Vec2Tags).map (fun r => List.ofFn r.1)
      = some [82, 46, 21, 46, 44, 25, 31, 8, 18] := by decide +kernel

/-- Initial 49-item witness stack of `AllBlClllllf 424` (`h = 9, c = 3`), top first. -/
def tag424Witness : List TagItem :=
  let grp (ℓ : ℕ) : List TagItem := [.num ℓ, .pubB ℓ, .opening ℓ, .pubA ℓ, .shortSig ℓ]
  grp 1 ++ grp 2 ++ grp 3 ++ grp 4 ++ grp 5 ++ grp 6 ++ grp 7 ++ grp 8 ++ grp 9 ++
    [.tag 3, .tag 2, .tag 1, .sigOrd]

/-- Initial stack of `AllBlClllllf 424`: 82 pool entries above the 49 witness items. -/
def tag424InitStack : List TagItem := List.replicate 82 .pool ++ tag424Witness

/-- Expected 37-item ECDSA stack left after `AllBlClllllf 424` pick + cleanup phase. -/
def tag424EcdsaStack : List TagItem :=
  let egrp (ℓ : ℕ) : List TagItem := [.pubB ℓ, .opening ℓ, .pubA ℓ, .shortSig ℓ]
  egrp 1 ++ egrp 2 ++ egrp 3 ++ egrp 4 ++ egrp 5 ++ egrp 6 ++ egrp 7 ++ egrp 8 ++ egrp 9 ++
    [.sigOrd]

/-- **Symbolic pick-code run of `AllBlClllllf 424` (`N = 82, h = 9, c = 3`)** using `MultiPins113`'s
    symbolic stack machine, verifying all 21 fixed depths, `RollShape` at every variable `OP_ROLL`,
    cleanup of 70 pool entries (`35 OP_2DROP`), and the resulting 37-item ECDSA stack. -/
def tag424SymRun : Option (TagLog × List TagItem) := do
  let s : TagLog × List TagItem := (⟨[], []⟩, tag424InitStack)
  -- pin 1 (`w_8`, `w_2`, `w_1`, `4`-join)
  let s ← symFetch (.num 8) false 117 s
  let s ← symFetch (.num 2) false 88 s
  let s ← symFetch (.num 1) false 84 s
  let s ← symJoin 1 3 s
  let s ← symVar (.joined 1) s
  let s ← symFetch (.tag 1) false 129 s
  let s ← symDigest s
  -- positions 1, 2
  let s ← symLookup 1 84 s
  let s ← symLookup 2 86 s
  -- pin 2 (`w_7`, `w_3`, `2`-join)
  let s ← symFetch (.num 7) false 108 s
  let s ← symFetch (.num 3) false 89 s
  let s ← symJoin 2 2 s
  let s ← symVar (.joined 2) s
  let s ← symFetch (.tag 2) false 123 s
  let s ← symDigest s
  -- position 3
  let s ← symLookup 3 89 s
  -- pin 3 (`w_6`, `w_5`, `w_4`, `4`-join)
  let s ← symFetch (.num 6) false 101 s
  let s ← symFetch (.num 5) false 97 s
  let s ← symFetch (.num 4) false 93 s
  let s ← symJoin 3 3 s
  let s ← symVar (.joined 3) s
  let s ← symFetch (.tag 3) false 119 s
  let s ← symDigest s
  -- positions 4 to 8
  let s ← symLookup 4 93 s
  let s ← symLookup 5 95 s
  let s ← symLookup 6 97 s
  let s ← symLookup 7 99 s
  let s ← symLookup 8 101 s
  -- position 9 (free lookup)
  let s ← symFetch (.num 9) false 103 s
  let s ← symLookup 9 104 s
  -- 35 OP_2DROP
  if (s.2.take 70).all (· == .pool) ∧ 70 ≤ s.2.length then some (s.1, s.2.drop 70) else none

/-- The 21 fixed fetches of `AllBlClllllf 424` as `(d, t, n, P)`. -/
def tag424Fetches : List (ℕ × ℕ × ℕ × ℕ) :=
  [(117, 0, 0, 82), (88, 1, 1, 82), (84, 2, 2, 82), (129, 4, 3, 81), (84, 3, 2, 80),
   (86, 2, 1, 79), (108, 1, 1, 79), (89, 2, 2, 79), (123, 4, 3, 78), (89, 3, 2, 77),
   (101, 2, 2, 77), (97, 3, 3, 77), (93, 4, 4, 77), (119, 6, 5, 76), (93, 5, 4, 75),
   (95, 4, 3, 74), (97, 3, 2, 73), (99, 2, 1, 72), (101, 1, 0, 71), (103, 0, 0, 71),
   (104, 1, 0, 70)]

theorem tag424_symbolic_depths :
    tag424Witness.length = 49
    ∧ (tag424SymRun.map fun r => r.1.fetches) = some tag424Fetches
    ∧ (tag424SymRun.map fun r => r.1.rolls.map fun st => (aboveOf st).length)
        = some [3, 2, 1, 3, 2, 5, 4, 3, 2, 1, 0, 0]
    ∧ (tag424SymRun.map fun r => r.1.rolls.map fun st => st.count .pool)
        = some [82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71]
    ∧ (tag424SymRun.map Prod.snd) = some tag424EcdsaStack := by decide +kernel

theorem tag424_rolls_shape :
    ∃ r, tag424SymRun = some r ∧ ∀ st ∈ r.1.rolls, RollShape st := by
  refine ⟨_, Option.get_mem (by decide +kernel : tag424SymRun.isSome), ?_⟩
  decide +kernel

theorem tag424_stack_soundness_arith :
    tag424Fetches.length = 21
    ∧ tag424Fetches.all (fun f => decide (f.2.2.2 + f.2.1 ≤ f.1)) = true
    ∧ tag424Fetches.all (fun f => decide (82 + f.2.2.1 ≤ f.1)) = true
    ∧ tag424Fetches.all (fun f => decide (f.1 ≤ 129)) = true
    ∧ (tag424Fetches.filter (fun f => decide (128 ≤ f.1))).length = 1
    ∧ 82 - 12 = 70 ∧ 2 * 35 = 70
    ∧ (∀ w0 : ℕ, w0 - (5 * 9 + 3) = 1 ↔ w0 = 49) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num,
    fun w0 => by omega⟩

end PQSB
