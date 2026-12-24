# Practical Quantum Safe Bitcoin: Lean 4 formalization

Formal statements and machine-checked proofs for the counting and the algebra behind the
constructions of *Practical Quantum Safe Bitcoin. Introspection Signatures: Hash-Based One-Time
Signatures for Bitcoin Script* (`introspection-pqsb.tex`). Section, theorem, lemma and proposition
numbers in this file and in the docstrings refer to that paper.

This development does not prove the paper's Theorem 1, the security of one round of the
introspection signature of Construction 1. The companion development `introspection-lean` proves
Theorem 1, as `Introspection.theorem_five`.

- Lean 4.36.0 with Mathlib v4.36.0.
- 28 Lean files in `PQSB/` (plus `PQSB.lean` and `Audit.lean`).
- No `sorry`, no `native_decide`, no added axioms. Every declaration depends on at most the three
  standard axioms `propext`, `Classical.choice` and `Quot.sound`. This was checked over every
  declaration of this project in the `PQSB` namespace with `Lean.collectAxioms`.
- Run `lake build` and `lake env lean Audit.lean` to verify all modules and printed axiom sets.

## Names and notation

The paper has two constructions.

- **PQSB-legacy** (Section 6, Appendix C). Its results carry the prefix `legacy`.
- **PQSB-segwit** (Section 7, Appendix D). In the paper this is the 113-commitment
  multi-position pin lock, the lock with tags that the implementation builds (`docs/tags.md`
  there): `N = 113` commitments, `h = 8` positions, and `c = 3` multi-position pins, each
  checked before the positions it binds (`{1, 2, 7}`, `{3, 6}` and `{4, 5}`), giving `μ = 1`
  unique arrangement (or `μ ≤ 2` at 95 bits). Its results carry the prefix `tag` / `tag113`
  and are in `MultiPins113.lean`.
- **The earlier 105-commitment multi-position pin (PPT) layout** (in earlier versions of the
  paper; no code builds it): `N = 105`, `h = 8`, `c = 3`, each pin checked after its positions.
  Its results carry the prefix `ppt` / `multi` and remain in `MultiPins.lean`, and
  `MultiPins113.lean` reuses its secp256k1 certificates for the 80- to 96-bit targets. The earlier
  single-position-pin layouts (`N = 79, h = 9, c = 4, μ = 120` and
  `N = 110, h = 8, c = 4, μ = 24`, measured in Section 8.1) carry the prefix `segwit` and
  remain in `Pins*.lean`. The still earlier results with the prefix `segwit_nopins` are about
  the lock without pins (`N = 90, h = 10` and `N = 121, h = 9`).

The statements about the distance predicate, Lemma 1 and the chained-digest bound of Appendix B
do not depend on the lock. The chained-digest bound is proved with the factor `h!`.

The prose follows the paper's notation: `k` slots, security parameter `λ`, and the constant
`κ = 2⁻¹ mod q`. In the Lean statements `κ` appears as `2⁻¹`, and a difference
`d = (z₀ - z₁) / κ` as `2 * (z₀ - z₁)`. The number of slots is the variable `k`, or `n` in the
general formulas of `Work`.

## Build

```
lake exe cache get    # prebuilt Mathlib
lake build
```

`lake build` finishes without errors or warnings with Lean 4.36.0 and Mathlib at the commit pinned
in `lake-manifest.json`, which is the tag `v4.36.0`. That build used an already compiled Mathlib,
so `lake exe cache get` was not exercised. If lake objects to `lake-manifest.json`, delete it and
run `lake update`.

## What is proved

"Count" means the number of digests in a finite set. A probability over uniform independent
digests is that count divided by the size of the digest space.

The first column gives the place in the paper, by number and by name. The last rows are results
about the earlier lock without pins, which the paper does not contain.

| Paper | Result | Lean | File |
| --- | --- | --- | --- |
| Proposition 2 (Expected signing work), Section 4.5 (Cost) | `E[T_sign] = ∑ c_i / ∏_{j≥i} θ_j` | `expected_signing_work` | `Work` |
| Proposition 2, identical slots | `E[T_sign] = c_s ∑_{j=1}^k θ^-j` | `expected_signing_work_identical` | `Work` |
| Section 4.5, forgery work: the display after Proposition 2 | `E[T_forge] ≥ c_f ∑_{j=1}^k α^-j`, and `≥ c_f / α^k` | `forgery_work_lower_bound`, `forgery_work_ge` | `Work` |
| Section 4.5, "the signer's expected time is approximately `k c_s`" | `k c_s ≤ E[T_sign] ≤ k c_s / θ^k` for identical slots. The paper states the approximation only | `signing_work_bounds` | `Work` |
| Section 5.2.1 (The predicate for `h = 1`) | `dist_q(a, b) = |a - b|` for the representative in `{-(q-1)/2, …, (q-1)/2}` | `distq_eq_natAbs_valMinAbs` | `Distance` |
| Section 5.2.1 (The predicate for `h = 1`) | Acceptance set `(W_L - s) ∪ (W_L + s)` | `distPred_iff_mem_accSet` | `Distance` |
| Section 5.2.1 | `4L` accepted values, `p = 4L/q` | `card_accSet`, `card_pairs_diff_mem` | `Distance` |
| Section 5.2.1 | `α = p`, `θ = N p` | `card_accSet`, `card_exists_distPred` | `Distance` |
| Section 5.2.1 | The packing condition `4N(L+1) < q` is sufficient | `exists_separated` | `Packing` |
| Section 5.2.1, "The displayed parameters satisfy the sufficient packing condition" | `4N(L+1) < q` for the largest threshold `L_31` and `N = 90`, `N = 121`, the list sizes of the lock without pins | `packing_condition` | `Params` |
| Section 5.2.2 (The predicate for `h > 1`) | `θ = (N)_h p^h`, `α = h! p^h`, `θ/α = C(N,h)` | `theta_alpha`, `theta_alpha_of_packing` | `Counting`, `Packing` |
| Section 5.2.2 | `(z_0..z_h) ↦ (z_0, d_1..d_h)` is invertible | `diffs_bijective`, `card_dAt_mem` | `Counting` |
| Section 5.2.3 (An ECDSA relation for the distance predicate), "Correctness for the signer" | The signer's witness passes the four checks | `signer_correct` | `ECDSA` |
| Section 5.2.3, "ECDSA acceptance implies the distance predicate" | Acceptance implies `d + es = au` and the distance predicate | `distPred_of_ECV_fixed_r` | `ECDSA` |
| **Lemma 1** (Relaxed predicate), Section 5.2.4; proof in Appendix A (Soundness of the relaxed predicate) | `p_acc ≤ p + Δ_D` | `lemma1`, `lemma1_card`, `relaxed_imp`; with the secp256k1 constants, `lemma1_secp` | `Lemma1`, `Params` |
| Section 5.2.4 (The relaxed ECDSA predicate) | Honest signatures satisfy the relaxed predicate | `relaxed_of_distPred` | `Lemma1` |
| Section 5.2.4, `h` independent pairs | `α ≤ h! (p + Δ_D)^h` | `relaxed_alpha_independent` | `Alpha` |
| Section 5.2.4, "Reusing transaction hashes"; proof in Appendix B (Reusing hashes between neighboring positions) | Chained-digest bound `α ≤ h! ∏ p_ℓ + ∑_ℓ (h)_ℓ (∏_{j<ℓ} p_j) Δ_ℓ`, with the factor `h!` | `shared_bound`, `relaxed_alpha_shared`, `relaxed_alpha_shared'`; with the secp256k1 constants, `segwit_nopins_secp` | `Shared`, `Alpha`, `Params` |
| Section 5.2.4; Appendix A | `Len(r) = 21`; `r, q - r ≥ p_curve - q` | `derLen_secpR`, `secpR_ge` | `Params` |
| Appendix A.4 (Exact encoding counts and numerical bounds) | `n_a`, and `K_D`, `J_D` as double sums | `nLen_one`, `nLen_mid`, `nLen_top`, `KD_eq_double_sum`, `JD_eq_double_sum` | `DER` |
| Appendix A.4 | Table of `Δ_D`, `D = 55..59` | `Delta_55`, `Delta_56`, `Delta_57`, `Delta_58`, `Delta_59` | `Params` |
| Section 6.1 (The composed construction), "Search probabilities"; also Section 4.2, "Attempts" | `θ = 1 - (1 - θ_0)^m` | `card_exists_mem` | `Counting` |
| Section 6.1, "Signing work" | `c_s = τ_h θ/θ_0`, `E[T_sign] = (τ_h/θ_0) ∑_{j=0}^{k-1} θ^-j` | `subset_search_cost`, `composed_signing_work` | `Work` |
| Section 6.1, "Search probabilities" | Exhaustion `≤ k (1-θ_0)^m ≤ k e^(-m θ_0)` | `exhaustion_bound` | `Work` |
| Section 6.2.2 (Adversarial acceptance probability) | "All selections are fixed" | `scalar_selection_fixed`, `aux_selection_fixed` | `Legacy` |
| Section 6.2.2 | `α_i ≤ p_{D_i} + Δ_{D_i}`, no assignment factor | `relaxed_alpha_fixed` | `Alpha` |
| Section 6.2.2, the boxed bound; it is the last term of Theorem 2 for PQSB-legacy | The term `(Q+1) ∏ (p_{D_i} + Δ_{D_i})` | `legacy_search_bound` | `Legacy` |
| Section 6.2.3 (Honest signing work); Appendix E (Signing-time and cost projections) | `Q_0`, `Q_i`, and `p_D - p_{D-1}` | `legacy_trials`, `visited_trials`, `card_accSet_sdiff` | `Work`, `Distance` |
| Section 6.2.2 (Adversarial acceptance probability), Table 2, Appendix E | PQSB-legacy targets 124, 132, 140, and the plotted points 92 to 116 | `legacy_target_124`, `legacy_target_132`, `legacy_target_140`, `legacy_curve_targets` | `Params` |
| Appendix E | `p_56 - p_55 = (255/256) · 2^225 / q` | `honest_probability_56` | `Params` |
| Appendix E | Subset counts of PQSB-legacy at 124 and 140 bits | `subset_counts_124`, `subset_counts_140` | `Resources` |
| **Theorem 2** (One-time unforgeability in Script), last term; Appendix F (Proof of Theorem 2), Step 3 | Search bound `(Q+1) α` for an adaptive adversary | `Strategy.search_bound`, `Strategy.search_bound_output` | `Search` |
| Appendix C (PQSB-legacy implementation): C.1, C.2, C.4, and the layout invariant in the proof of Lemma 2 in C.3 | Operations `195 + t_1`, 57 stack items, script sizes, depth constants, boundary depth, scriptSig and spend sizes, commitments and stack peaks | `legacy_ops`, `legacy_stack_items`, `legacyBytes`, `legacy_script_sizes`, `legacy_depths`, `legacy_boundary`, `legacy_scriptsig`, `legacy_commitments` | `Resources` |
| Section 8.2 (Transaction fees) | Fees of 99, 22,996 and 4,129 satoshis (PQSB-legacy and P2WSH funding); 2,811 and 2,813 satoshis (113-commitment PQSB-segwit; 2,719 and 2,721 for the earlier 105-commitment layout) | `fees`, `tag113_fees`, `ppt_fees` | `Resources`, `MultiPins113`, `MultiPins` |
| Section 7.3 ("The signer's advantage") | Without pins the operation count `16h + ⌈(N-h)/2⌉ + 1` allows `N = 152` at `h = 8` and `N = 121` at `h = 9` | `ppt_nopins_max_eight`, `segwit_nopins_max_commitments` | `MultiPins`, `Resources` |
| Proposition 3 (Search simulators), case 1, Section 5.2.6 (Simulating the search) | One challenge per position: for any set of assignments that the signer releases, a successful real round has exactly the simulator's distribution (1-simulatable) | `SimOne.realProb_eq_simProb`, `SimOne.snd_bijOn`, `SimOne.card_successful` | `Simulate` |
| Proposition 3, case 2, Section 5.2.6 | Subset-dependent challenges: real `≤ Γ ·` simulated, with equality on outcomes the real slot can produce, `Γ = N(1-(1-x)^m)/(1-(1-Nx)^m)` and `1 ≤ Γ ≤ N` | `SimSubset.realProb_le`, `SimSubset.realProb_singleton`, `SimSubset.gammaLoss_bounds` | `Simulate` |
| Earlier 105-commitment layout, no longer in the paper | The 105-commitment multi-position pool rule (`j_2 - j_1 + 51`, `|j_4 - j_3|`, `j_5 + j_6 - j_7`), equivalence to the Script depth-driven `OP_ROLL` rule, permutation invariant (11 distinct commitments, 8 gates disjoint from 3 tags, 94 left), invariance under exposing gate tags, and a concrete disclosure with `μ = 1` unique arrangement | `multiPoolRun`, `multiPoolRun_of_depth`, `exists_depth_of_multiPoolRun`, `multiPoolRun_perm`, `injective_of_multiPicks`, `disjoint_of_multiPicks`, `card_used_of_multiPicks`, `isMultiArrangement_iff_union`, `multiArrangementCount_pptExample` | `MultiPins` |
| Appendix B, last paragraph; Section 7.3 ("Security") | Chained-digest bound with `μ` arrangements in place of `h!`: `α ≤ μ ∏ p_i + ∑_i (h)_i (∏_{j<i} p_j) Δ_i` | `shared_bound_assign`, `relaxed_alpha_arranged`, `relaxed_alpha_multipinned`, `relaxed_alpha_arranged_prob`, `multipinned_secp` | `PinsAlpha`, `PinsParams`, `MultiPins` |
| Earlier 105-commitment layout, no longer in the paper | For the 105-commitment multi-position pin lock (`h = 8, c = 3`): forgery targets 80.00, 88.00, 95.00 (`μ = 2`), and 96.00 (`μ = 1`) bits, exceptional terms `2^-102.94`, `2^-110.63`, `2^-118.37`, packing condition for `N = 105`, `(105)_8 ≈ 2^53.32`, and raw nonce counts before the empirical factor `p_tot` | `ppt_target_80`, `ppt_target_88`, `ppt_target_95`, `ppt_target_96`, `ppt_exc_terms`, `ppt_forgery_80`, `ppt_forgery_88`, `ppt_forgery_95`, `ppt_forgery_96`, `ppt_packing_condition`, `ppt_falling_factorial`, `ppt_raw_nonce_counts` | `MultiPins` |
| Earlier 105-commitment layout, no longer in the paper | 201 operations (maximal `N = 105`), 2,526 script bytes, 44 witness items, 33 checks, witness/weight/vsize bounds (1,182 and 1,183 vbytes), symbolic verification of all 26 fixed fetch depths, pool-isolation margins (`≥ 105 + t_top`, `≤ 127`), and cleanup/`CLEANSTACK` arithmetic | `ppt_ops_table`, `ppt_max_commitments`, `ppt_bytes`, `ppt_witness_items`, `ppt_witness_sizes`, `ppt_symbolic_depths`, `ppt_stack_soundness_arith` | `MultiPins` |
| Section 7.2 (Step 2: multi-position pins), Appendix D | For the 113-commitment lock (`N = 113, h = 8, c = 3`), the pool rule: the check over the openings and the tags (`p_1 = w_7 - w_2 + w_1 - 3`, `p_2 = |w_6 - w_3| - 3`, `p_3 = |w_5 - w_4| - 4`, `w_ℓ = j_ℓ + u_ℓ`), equivalence to the depth-driven `OP_ROLL` rule as a function of `w`, permutation invariant (11 distinct commitments, 8 openings disjoint from 3 tags, 102 left), arrangements as pairs of an order and an aim (orders ≤ pairs, the released pair is one), invariance under exposing tags, and a concrete disclosure with `μ = 1` | `tagPoolRun`, `tagPoolRunDepth`, `tagPoolRun_of_depth`, `tagPoolRunDepth_of_tagPoolRun`, `tagPoolRun_perm`, `injective_of_tagAccepts`, `disjoint_of_tagAccepts`, `card_used_of_tagAccepts`, `rest_length_of_tagAccepts`, `tagOrderCount_le`, `one_le_tagArrangementCount`, `isTagArrangement_iff_union`, `tagArrangementCount_example`, `tagOrderCount_example` | `MultiPins113` |
| Section 7.4 ("What is established") | Kernel searches over the arrangements of a disclosure and over the tags of an order, and a cross-check of the model against `p2wsh_tags.py` on 21 vectors (`run`, `solve_tags`, `arrangements`; 11 orders without tags, arrangement counts 1, 2 and 3), drawn and written by `scripts/tag113_vectors.py` | `tagSearch_sound`, `tagArrangementCount_eq_of_search`, `tagSolve_sound`, `tagAccepts_filter_of_solve`, `tagExample_tags`, `tagVec01_run` to `tagVec21_count` | `MultiPins113` |
| Appendix B, last paragraph; Section 7.3 ("Security"); Section 7.4, Table 1, Table 2 | Chained-digest bound with `μ` pairs in place of `h!`, over orders and over pairs, and its probability form; forgery targets 64.00 and 72.00 bits (`μ = 1`), with exceptional terms `2^-87.12` and `2^-95.03`, and 80.00, 88.00, 95.00 (`μ ≤ 2`) and 96.00 bits from the certificates of the 105-commitment lock | `relaxed_alpha_tagged_orders`, `relaxed_alpha_tagged`, `relaxed_alpha_tagged_prob`, `tagged_secp`, `tag113_target_64`, `tag113_target_72`, `tag113_exc_terms`, `tag113_forgery_64`, `tag113_forgery_72`, `tag113_forgery_80`, `tag113_forgery_88`, `tag113_forgery_95`, `tag113_forgery_96` | `MultiPins113` |
| Section 5 (key generation), Section 7.3 ("The signer's advantage") | Packing condition for `N = 113` (0.179 bits of room), `(113)_8 ≈ 2^54.20`, and raw nonce counts `2^9.85` to `2^41.85` before the empirical factor `p_tot` | `tag113_packing_condition`, `tag113_falling_factorial`, `tag113_raw_nonce_counts` | `MultiPins113` |
| Section 7.3 ("Resources"), Section 8.2, Appendix D ("Resource counts", "Transaction size", "Stack soundness") | 201 operations (maximal `N = 113`), 2,686 script bytes, 44 witness items, 33 checks, 19 fixed depths in 107 bytes of pick code, witness numbers below 128, sizes of 1,222 and 1,223 vbytes (1,179 without the `OP_RETURN` output), fees of 2,811 and 2,813 satoshis, a symbolic run of all 19 fixed fetches with pool-isolation margins (`≥ P + t`, `≥ 113 + n`, `≤ 155`), and cleanup/`CLEANSTACK` arithmetic | `tag113_blocks`, `tag113_ops_table`, `tag113_max_commitments`, `tag113_bytes`, `tag113_witness_items`, `tag113_numbers_lt`, `tag113_witness_sizes`, `tag113_fees`, `tag113_symbolic_depths`, `tag113_rolls_shape`, `tag113_stack_soundness_arith` | `MultiPins113` |
| Section 8.1 (earlier single-position-pin layout: `N = 79, h = 9, c = 4`) | Pool rule, `W = 45407401354224000 ≈ 2^55.33`, arrangements in multiples of 120, 88.093- and 80.093-bit forgery targets, nonce counts without `0.95`, 201 ops, 1,985 script bytes, 1,103 vbytes | `picks`, `card_picks_isSome`, `arrangementCount_eq`, `segwit_target_88`, `segwit_forgery_88`, `segwit_nonce_88`, `segwit_ops`, `segwit_bytes` | `Pins`, `PinsParams`, `PinsResources` |
| Section 8.1 (earlier single-position-pin layout: `N = 110, h = 8, c = 4`) | 91.415-bit lock: `W = 12137418536760000 ≈ 2^53.43`, arrangements in multiples of 24, forgery target, nonce count, 201 ops, 45 witness items, 33 checks | `pinWays_segwit91`, `card_picks_segwit91`, `arrangementCount_segwit91`, `segwit_target_91`, `segwit_forgery_91`, `segwit_nonce_91`, `segwit91_resources` | `PinsLevel91` |
| Not in the paper: earlier lock without pins | Expected position lookups `Q_lookup`, and `Q_nonce = 1/θ`, for `N` commitments and `h` positions | `segwit_nopins_lookups` | `Work` |
| Not in the paper: earlier lock without pins | `Q_nonce ≈ 2^37.886` and `Q_lookup ≈ 2^37.890` for 90 commitments and ten positions | `segwit_nopins_Q_nonce`, `segwit_nopins_Q_lookup` | `Params` |
| Not in the paper: earlier lock without pins | Target 80.195 bits, with terms `2^-80.209` and `2^-86.875`; other lengths give 64.209, 72.209, 88.194, 96.193 and 104.189 bits | `segwit_nopins_target_80`, `segwit_nopins_terms_80`, `segwit_nopins_curve_targets` | `Params` |
| Not in the paper: variant without pins, 121 commitments and nine positions | Target 84.530 bits; `Q_nonce ≈ 2^41.221` | `segwit_nopins_target_nine`, `segwit_nopins_nine_Q_nonce` | `Params` |
| Not in the paper: earlier lock without pins | 2,205 script bytes, 201 operations, at most 90 commitments at ten positions, witness and 1,173 vbytes, ratio to an 88-commitment layout | `segwit_nopins_bytes`, `segwit_nopins_ops`, `segwit_nopins_max_commitments` (first part), `segwit_nopins_witness`, `descFactorial_ratio` | `Resources` |
| Not in the paper: variant without pins, 121 commitments and nine positions | 2,861 script bytes, 201 operations, witness and 1,289 vbytes | `segwit_nopins_nine_selection_bytes`, `segwit_nopins_nine_bytes`, `segwit_nopins_nine_ops`, `segwit_nopins_nine_witness` | `Resources` |
| Not in the paper: earlier lock without pins and its variant | Fees of 2,698 and 2,965 satoshis | `fees`, conjuncts 2 and 3 | `Resources` |
| Section 5.2.3–5.2.4, Appendix A (secp256k1 instantiation) | Kernel-checked Pocklington primality proofs for `secpQ` and `secpP`, affine curve `y² = x³ + 7`, 445-step slope-witness certificate proving `secpQ • G = 0` and `2 • R = G`, cubic non-residuacity 2-torsion freeness, concrete `CurveData secpQ Secp256k1Subgroup` (`r.val = secpR`, `c = secpP - secpQ`, `≤ 4`/`≤ 2` fiber bound; cofactor-1 `⟨G⟩ = E(𝔽_p)` is not proved), and unconditional secp256k1 corollaries | `secpQ_prime`, `secpP_prime`, `secpQ_smul_secpG`, `two_smul_secpR_pt`, `secp256k1CurveData_r_val`, `lemma1_secp_unconditional`, `legacy_search_bound_secp_unconditional`, `tag113_forgery_64_unconditional`..`96_unconditional` | `Secp256k1Prime`, `Secp256k1Cert`, `Secp256k1` |
| Appendix A.4 & `implementation-app` tag layouts | Standalone `Δ_54` (`2^-121.418 < Δ_54 < 2^-121.417`), `AlBllCllllf 224` (`N=113, h=8, c=3, cap=2`, levels 79/87/95), and `AllBlClllllf 424` (`N=82, h=9, c=3, cap=4`, levels 77/85/93): pool rules, depth equivalence, permutation invariants, forgery bounds, resources, cross-check vectors, and kernel-checked symbolic fixed-depth runs (`tag224SymRun`, `tag424SymRun`) | `Delta_54`, `tag224PoolRun_perm`, `tag224_targets`, `tag224_forgery_79`/`87`/`95`, `tag224_resources`, `tag224_vectors`, `tag224_symbolic_depths`, `tag224_stack_soundness_arith`, `tag424PoolRun_perm`, `tag424_targets`, `tag424_forgery_77`/`85`/`93`, `tag424_packing_condition`, `tag424_raw_nonce_counts`, `tag424_resources`, `tag424_vectors`, `tag424_symbolic_depths`, `tag424_stack_soundness_arith` | `ExtraTags` |
| Proposition 3 (last sentence), Section 5.2.1, Section 5.2.6, Appendix E | Slot-factor multiplication; SHA-256 mod-`q` TV bias `< 2^-127.65`, mixture decomposition & full `(ZMod q)²` difference convolution bounds, `Δ_D ≤ 4`; bucketed scalar separation & conditional min-entropy `χ` (`244.99` SegWit, `249.36` Legacy); reused-subset-hash window-overlap `δ`, exact `tsum` geometric moments `E[T_ρ]` & `E[T_ρ(T_ρ - 1)]`, closed-form enclosure `Ψ_+/Ψ_model < 1.000016` (124-bit); algebraic density-ratio & numerical enclosures for correlated `(4,4,4)` `Γ ≤ 5.43` (124-bit) & `≤ 4.67` (132-bit); zero-key redraw corrections (`h=8` `< 1 + 2^-251.9`, `h=9` `< 1 + 2^-251.8` SegWit; unconditional `< 2^-220` for 124/132-bit and `< 2^-203` for 140-bit Legacy) | `prop3_slots_multiply`, `sha256ModQ_tv_le`, `sha256ModQ_tv_secp`, `sha256ModQProb_decomp`, `sha256ModQ_diff_conv_bounds`, `sha256ModQ_pair_factor_le_four`, `bucketed_windows_disjoint`, `bucketed_min_entropy_secp`, `two_window_overlap_count`, `geometric_first_moment_tsum`, `geometric_second_factorial_moment_tsum`, `reuseDelta_secp_bounds`, `correlated_gamma_density_ratio`, `correlated_gamma_124`, `correlated_gamma_132`, `psiPlus_ratio_124`, `segwit_zero_key_bounds_real`, `legacy_zero_key_error_124_132_140`, `legacy_zero_key_124_unconditional`, `legacy_zero_key_132_unconditional` | `PaperBounds` |
| Appendix D ("Stack soundness") & Appendix C.3 (stack invariants for Lemma 2, `lem:impl`) | Byte-length-aware SegWit stack model (`≤ 4`-byte `CScriptNum`, 20-byte digests/originals, 33/65-byte pubkeys, `CLEANSTACK`) connected to `tag113SymRun`/`tag224SymRun`/`tag424SymRun` plus executable multi-step variable-`OP_ROLL` transition soundness (`SegWitVarRun`); PQSB-legacy scalar-check dichotomy, executable collected-signature block loop (`legacyBlockSize`), and exact Appendix C.3 retained-signature boundary recurrence (`d_{j+1} = d_j - 1 - δ_j`) proving both `d_k ∈ {0,-1}` and `r_t = 1` failure mechanisms | `segwit_roll_above_fails`, `segwit_cleanup_below_fails`, `segwit_fixed_roll_misses_originals`, `segwit_cleanstack_witness_count`, `segwit_all_layouts_symbolic_isolation`, `segwitVarRun_all_hit_pool`, `legacy_scalar_check_dichotomy`, `legacyBlockSize_eq_forces_all_outside`, `legacy_block_fetch_disjoint`, `legacy_earlier_pull_hits_boundary`, `legacy_aux_selectors_no_witness_pull` | `ScriptSoundness` |

### Lemma 1 as stated in Lean

```lean
theorem lemma1 (C : CurveData q E) (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val)
    (D : ℕ) (s : ZMod q) (y0 y1 : Fin 256 → ZMod q) :
    ((univ.filter fun z : ZMod q × ZMod q => RelaxedAccepts C D s y0 y1 z.1 z.2).card : ℚ)
        / (q : ℚ) ^ 2
      ≤ pD C D + DeltaD C D
```

`RelaxedAccepts C D s y0 y1 z0 z1` says that some witness exists: keys `A, B` and a short
signature `T = (x, t, v)` with nonzero scalars, `7 + Len(x) + Len(t) ≤ D`, and all four ECDSA
checks accepting. The witness is quantified after the digests, so it may depend on them.
`y0, y1` are the digests for the other hash-type bytes and are arbitrary. `pD` and `DeltaD` are
`4 L_b / q` and `4 L_c / q + 256 (16 K_D + 48 J_D) / q²`, with `K_D` and `J_D` defined as the
cardinalities in the paper.

The two hypotheses say that `R, -R` are the only points with first component `r`, and that
`q - r ≥ p_curve - q`. `lemma1'` derives the first from `r ≥ p_curve - q`. `lemma1_secp`
discharges both for the secp256k1 constants, for every byte limit `D`.

## Model and hypotheses

The proofs are about the following model. Each item is a place where the Lean statement and the
paper's informal statement have to be compared by a reader.

1. **The curve group** is a vector space `E` over `ZMod q` with `q` prime, a generator `G ≠ 0`,
   and a first-component map `xc : E → ZMod q`. The structure `CurveData` assumes that opposite
   points share a first component, and that a first component `x` has at most two nonzero
   points, or four when `x < c` (`c = p_curve - q`). These are the facts used in Appendix A.
   Nothing about discrete logarithms is assumed. `Secp256k1Prime.lean`, `Secp256k1Cert.lean`, and
   `Secp256k1.lean` now discharge all of these hypotheses unconditionally for the prime-order
   generator subgroup `Secp256k1Subgroup = ⟨G⟩` of the real secp256k1 curve: kernel-checked
   Pocklington certificates prove `secpQ.Prime` and `secpP.Prime`, a 445-step affine
   slope-witness certificate proves `secpQ • G = 0` and `2 • R = G` on `y² = x³ + 7`, cubic
   non-residuacity proves 2-torsion freeness, and `secp256k1CurveData` constructs an explicit
   `CurveData secpQ Secp256k1Subgroup` instance with `r.val = secpR` and `c = secpP - secpQ`
   (cofactor `1`, i.e., `⟨G⟩ = secpW.Point` via Hasse's bound, is not proved in Lean; `ECDSA.lean`
   quantifies over the prime-order group `E`, which `Secp256k1Subgroup` satisfies directly).
   The earlier parametric theorems remain untouched alongside unconditional secp256k1 corollaries
   (`lemma1_secp_unconditional`, `tag113_forgery_*_unconditional`, etc.).
   `Toy.lean` also gives a model for every odd prime.
2. **ECDSA verification** is the predicate `ECV` of the opening of Section 5: `Q ≠ 0`,
   `r, s ≠ 0`, `U = s⁻¹(yG + rQ) ≠ 0`, `xcoord(U) = r`. Signature scalars are integers in
   `[1, q-1]`.
3. **DER lengths**: `Len(x) = bitlength(x) / 8 + 1`. Strict-DER rules beyond the length bound
   are not modelled. Dropping them only enlarges the accepted set.
4. **Probabilities are counts.** Lemma 1 counts canonical digest pairs `(z_0, z_1)` in
   `(ZMod q)²` for arbitrary fixed digests of the other hash types. The step from this count to
   "a fresh trial" is the random-oracle model of Section 4.5, to which Lemma 1 refers.
5. **The random oracle** in `Search` is a uniform function from a finite label set to a finite
   challenge set, and the adversary is a decision tree of adaptive queries. One query returns a
   label's whole challenge, which is at least as strong as component-wise queries. The accepting
   sets are fixed before the oracle is sampled. In the proof of Theorem 2 (Appendix F) this is
   the situation of Step 3, after Step 1 has made every signing label fresh: the released base
   signature is independent of the challenges at every other label.
6. **Expected work** uses the paper's independent-trial model, which is the hypothesis of
   Proposition 2: `expectedWork A S = ∑' t, (1 - S)^t * A`.
7. **Numerical statements** are exact integer inequalities checked by the kernel. For example
   `Δ_59 ≈ 2^-82.304` is certified as `2^-82.305 < Δ_59 < 2^-82.303`. Each figure checked this
   way is confirmed to within one unit in its last decimal place.
8. **Shared digests.** `relaxed_alpha_shared` takes `z_0 = z_{i+1}` and `z_1 = z_i` at position
   `i`, following `d_i = (z_i - z_{i-1}) / κ` in Appendix B. `relaxed_alpha_shared'` proves the
   same bound with the two roles exchanged.

## Not formalized in this library

- **Theorem 1, Corollary 1, Theorem 2 (finite and unbounded $T \to \infty$), Proposition 1 (plain and hash-chain), nonzero $\varepsilon_{\mathrm{hid}}$, and end-to-end PQSB-SegWit/Legacy protocol instantiation** are formalized in the companion development `Paper/introspection-lean` rather than here; this library supplies the concrete secp256k1 curve, `α`, `Δ_D`, resource, and Script stack-soundness theorems.
- **Full Bitcoin Core consensus Script interpreter equivalence** (byte-level opcode VM, `FindAndDelete`, `OP_CODESEPARATOR`, strict-DER signature parser, consensus `CHECKMULTISIG`/`CHECKSIG` sighash serialization, and the unpinned `w_h` witness-number edge case when `u_h = 0`): `ScriptSoundness.lean` formalizes an abstract byte-length-aware stack model connecting directly to `tag113SymRun`/`tag224SymRun`/`tag424SymRun` and proving executable multi-step variable-`OP_ROLL` pool isolation (`segwitVarRun_all_hit_pool`) and the Appendix C.3 PQSB-legacy block-size and retained-signature boundary invariants (`legacyBlockSize_eq_forces_all_outside`, `legacy_earlier_pull_hits_boundary`, `legacy_aux_selectors_no_witness_pull`), rather than a bit-exact Bitcoin Core interpreter.
- **Correlated `(4,4,4)` probability-space construction and renewal inequality `Ψ ≤ Ψ_+`**: `PaperBounds.lean` proves the algebraic density-ratio formula (`correlated_gamma_density_ratio`), exact window-overlap `δ` bounds, exact `tsum` geometric moments, and the closed-form numerical enclosures `Γ ≤ 5.43` / `≤ 4.67` and `Ψ_+/Ψ_model < 1.000016`, taking `θ_real ≥ (1 - δ) θ₁ θ₂ θ₃` and the renewal upper bound `Ψ ≤ Ψ_+` from Section 5.2.6 / Appendix E as external modeling steps.
- **PQSB-segwit empirical Monte Carlo fractions**: `p_val ≈ 0.5118`, `f ≈ 0.6397` (`μ = 1`) / `0.8840` (`μ = 2`) for the 113-commitment lock (and empirical `p_tot` factors for `422`, `224`, `424`, `105`, and `79` layouts) remain empirical estimates outside the Lean proofs.
- **Quantum / QROM security and Section 8.3 (Interpreting the security level)**: security at rest and in flight, the comparison of forgery work with mining rewards, and quantum/QROM security remain explicitly open. No computational hardness or quantum/QROM security claim is proved in Lean.
- **QSB and PQB (Section 5.1)** concrete instantiations, which the paper only sketches (though `Paper/introspection-lean/Introspection/Script/HiddenOracle.lean` formalizes the general hidden-oracle $\varepsilon_{\mathrm{hid}}$ Theorem 2 reduction).

## Files

| File | Contents |
| --- | --- |
| `DER.lean` | `Len`, `L_a`, `K_D`, `J_D`, `n_a` (Section 5.2.4, Appendix A.4) |
| `Distance.lean` | `dist_q`, `W_L`, the distance predicate, counts (Section 5.2.1) |
| `ECDSA.lean` | `ECV`, `CurveData`, Section 5.2.3 |
| `Lemma1.lean` | the relaxed predicate, the exceptional set, Lemma 1 (Section 5.2.4, Appendix A) |
| `Counting.lean` | assignments, Section 5.2.2, differences |
| `Packing.lean` | separated scalars under `4N(L+1) < q` (Section 5.2.1) |
| `Shared.lean` | Appendix B |
| `Alpha.lean` | `α` bounds for the three layouts |
| `Search.lean` | adaptive random-oracle search bound (last term of Theorem 2) |
| `Legacy.lean` | PQSB-legacy, Section 6.2.2 |
| `Work.lean` | expected-work formulas (Sections 4.5, 6.1, 6.2.3) |
| `Params.lean` | secp256k1 constants and numerical bounds |
| `Resources.lean` | resource-count arithmetic (PQSB-legacy Appendix C and earlier unpinned SegWit) |
| `Simulate.lean` | search simulators, Proposition 3 (Section 5.2.6) |
| `Pins.lean` | earlier single-position-pin pool rule, count `W`, arrangements (Section 8.1) |
| `PinsAlpha.lean` | chained-digest bound with arrangements (Appendix B) |
| `PinsParams.lean` | general `arranged_secp` bound and earlier 79-commitment targets |
| `PinsResources.lean` | resource counts of the earlier 79-commitment single-position-pin lock |
| `PinsLevel91.lean` | earlier 110-commitment 91.42-bit single-position-pin lock |
| `MultiPins.lean` | earlier 105-commitment multi-position pin (PPT) layout, no longer in the paper: pool rule, `μ = 1` witness, forgery targets (80/88/95/96 bits), resources, fees, and its fixed depths |
| `MultiPins113.lean` | 113-commitment multi-position pin lock of Section 7 and Appendix D (the implementation's lock with tags, `docs/tags.md`): pool rule, arrangements as pairs, `μ = 1` witness, searches over arrangements and tags, cross-check with `p2wsh_tags.py`, forgery targets (64/72/80/88/95/96 bits), resources, sizes, fees, and the 19 fixed depths |
| `Toy.lean` | a model of the hypotheses |
| `Secp256k1Prime.lean` | kernel-checked Pocklington primality certificates proving `secpQ.Prime` (`Fact secpQ.Prime`) and `secpP.Prime` (`Fact secpP.Prime`) |
| `Secp256k1Cert.lean` | 445-step zero-subtraction affine slope-witness certificate data for `secpQ • G = 0` and `2 • R = G` |
| `Secp256k1.lean` | concrete secp256k1 curve `y² = x³ + 7`, cubic non-residuacity 2-torsion freeness, `Secp256k1Subgroup`, `secp256k1CurveData : CurveData secpQ Secp256k1Subgroup`, and unconditional secp256k1 corollaries |
| `ExtraTags.lean` | standalone `Delta_54`, `AlBllCllllf 224` (79/87/95-bit, `N=113, h=8, cap=2`), and `AllBlClllllf 424` (77/85/93-bit, `N=82, h=9, cap=4`) |
| `PaperBounds.lean` | Proposition 3 slot multiplication, SHA-256 mod-`q` TV bias, bucketed scalar min-entropy `χ`, reused-subset-hash `δ` and `Ψ_+/Ψ_model`, correlated `(4,4,4)` `Γ` (`≤ 5.43` / `≤ 4.67`), and zero-key redraw corrections |
| `ScriptSoundness.lean` | byte-length-aware SegWit Script stack soundness (`tag113SymRun`/`tag224SymRun`/`tag424SymRun` + executable `SegWitVarRun`, Appendix D items 1–3) and Appendix C.3 PQSB-legacy block-size & retained-signature boundary invariants for Lemma 2 (`lem:impl`) |
