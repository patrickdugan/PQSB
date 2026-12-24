import PQSB

-- Upstream core theorems
#check @PQSB.lemma1
#print axioms PQSB.lemma1
#print axioms PQSB.lemma1_secp
#print axioms PQSB.legacy_search_bound
#print axioms PQSB.SimOne.realProb_eq_simProb
#print axioms PQSB.SimSubset.realProb_le
#print axioms PQSB.tagged_secp
#print axioms PQSB.tag113_forgery_64
#print axioms PQSB.tag113_forgery_96

-- Paper bounds (Prop 3 product, SHA-256 mod-q bias, bucketed min-entropy,
-- reused subset hashes, correlated (4,4,4) Gamma, zero-key redraw corrections)
#print axioms PQSB.prop3_slots_multiply
#print axioms PQSB.prop3_prod_normalized
#print axioms PQSB.sha256ModQ_pair_factor_le_four
#print axioms PQSB.sha256ModQ_tv_le
#print axioms PQSB.sha256ModQ_tv_secp
#print axioms PQSB.sha256ModQProb_decomp
#print axioms PQSB.sha256ModQ_diff_perturbation
#print axioms PQSB.sha256ModQ_diff_conv_bounds
#print axioms PQSB.sha256ModQ_eps_le_p54
#print axioms PQSB.bucketed_scalars_separated
#print axioms PQSB.bucketed_windows_disjoint
#print axioms PQSB.bucketed_min_entropy_secp
#print axioms PQSB.two_window_overlap_count
#print axioms PQSB.slot_expected_trials_antitone
#print axioms PQSB.cond_prob_interval
#print axioms PQSB.geometric_first_moment_tsum
#print axioms PQSB.geometric_second_factorial_moment_algebra
#print axioms PQSB.geometric_second_factorial_moment_tsum
#print axioms PQSB.reuseDelta_secp_bounds
#print axioms PQSB.correlated_gamma_density_ratio
#print axioms PQSB.correlated_gamma_124
#print axioms PQSB.correlated_gamma_132
#print axioms PQSB.psiPlus_ratio_124
#print axioms PQSB.segwit_zero_key_factor
#print axioms PQSB.segwit_zero_key_factor_real
#print axioms PQSB.segwit_zero_key_bounds_real
#print axioms PQSB.legacy_zero_key_error_124_132_140
#print axioms PQSB.legacy_zero_key_bound_real
#print axioms PQSB.legacy_zero_key_124_unconditional
#print axioms PQSB.legacy_zero_key_132_unconditional
