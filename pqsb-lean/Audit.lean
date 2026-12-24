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

-- Gap 4: secp256k1 primality certificates and concrete CurveData instantiation
#check @PQSB.secpQ_prime
#check @PQSB.secpP_prime
#check @PQSB.secp256k1CurveData_r_val
#print axioms PQSB.pocklington_prime
#print axioms PQSB.secpQ_prime
#print axioms PQSB.secpP_prime
#print axioms PQSB.two_smul_secpR_pt
#print axioms PQSB.secpQ_smul_secpG
#print axioms PQSB.secp256k1CurveData_r_val
#print axioms PQSB.secp256k1CurveData_c
#print axioms PQSB.lemma1_secp_unconditional
#print axioms PQSB.segwit_nopins_secp_unconditional
#print axioms PQSB.legacy_search_bound_secp_unconditional
#print axioms PQSB.tagged_secp_unconditional
#print axioms PQSB.tag113_forgery_64_unconditional
#print axioms PQSB.tag113_forgery_72_unconditional
#print axioms PQSB.tag113_forgery_80_unconditional
#print axioms PQSB.tag113_forgery_88_unconditional
#print axioms PQSB.tag113_forgery_95_unconditional
#print axioms PQSB.tag113_forgery_96_unconditional

-- Gap 5: Delta_54, AlBllCllllf 224, and AllBlClllllf 424
#print axioms PQSB.Delta_54
#print axioms PQSB.four_Lmax_54
#print axioms PQSB.tag224PoolRun_perm
#print axioms PQSB.tag224PoolRun_of_depth
#print axioms PQSB.tag224PoolRunDepth_of_tag224PoolRun
#print axioms PQSB.tag224_targets
#print axioms PQSB.tag224_secp_unconditional
#print axioms PQSB.tag224_forgery_79
#print axioms PQSB.tag224_forgery_87
#print axioms PQSB.tag224_forgery_95
#print axioms PQSB.tag224_resources
#print axioms PQSB.tag224_vectors
#print axioms PQSB.tag224_symbolic_depths
#print axioms PQSB.tag224_rolls_shape
#print axioms PQSB.tag224_stack_soundness_arith
#print axioms PQSB.tag424PoolRun_perm
#print axioms PQSB.tag424PoolRun_of_depth
#print axioms PQSB.tag424PoolRunDepth_of_tag424PoolRun
#print axioms PQSB.tag424_targets
#print axioms PQSB.tag424_secp_unconditional
#print axioms PQSB.tag424_forgery_77
#print axioms PQSB.tag424_forgery_85
#print axioms PQSB.tag424_forgery_93
#print axioms PQSB.tag424_packing_condition
#print axioms PQSB.tag424_raw_nonce_counts
#print axioms PQSB.tag424_resources
#print axioms PQSB.tag424_max_commitments
#print axioms PQSB.tag424_vectors
#print axioms PQSB.tag424_symbolic_depths
#print axioms PQSB.tag424_rolls_shape
#print axioms PQSB.tag424_stack_soundness_arith

-- Gap 6a: Remaining paper bounds (Prop 3 product, SHA-256 mod-q bias, bucketed min-entropy,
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

-- Gap 6b: SegWit byte-length stack soundness & Appendix C.3 stack invariants for Lemma 2
#print axioms PQSB.ScriptSoundness.eqVerify_digest20_rejects_scriptNum
#print axioms PQSB.ScriptSoundness.checksig_rejects_original
#print axioms PQSB.ScriptSoundness.segwit_roll_above_fails
#print axioms PQSB.ScriptSoundness.rollStack_below_preserves_origCount
#print axioms PQSB.ScriptSoundness.segwit_cleanup_below_fails
#print axioms PQSB.ScriptSoundness.segwit_fixed_roll_misses_originals
#print axioms PQSB.ScriptSoundness.segwit_cleanstack_witness_count
#print axioms PQSB.ScriptSoundness.segwit_all_layouts_symbolic_isolation
#print axioms PQSB.ScriptSoundness.segwitVarRun_all_hit_pool
#print axioms PQSB.ScriptSoundness.legacy_scalar_check_dichotomy
#print axioms PQSB.ScriptSoundness.legacyBlockSize_eq_forces_all_outside
#print axioms PQSB.ScriptSoundness.legacy_block_fetch_disjoint
#print axioms PQSB.ScriptSoundness.legacy_earlier_pull_hits_boundary
#print axioms PQSB.ScriptSoundness.legacy_aux_selectors_no_witness_pull
