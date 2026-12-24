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
