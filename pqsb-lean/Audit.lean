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

-- secp256k1 primality certificates and concrete CurveData instantiation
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

-- Delta_54, AlBllCllllf 224, and AllBlClllllf 424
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
