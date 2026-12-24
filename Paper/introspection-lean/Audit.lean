import Introspection

#check Introspection.theorem_five

#print axioms Introspection.theorem_five
#print axioms Introspection.Sampled.sampled_decomposition
#print axioms Introspection.ClaimTwo.sampled_bound
#print axioms Introspection.ClaimThree.sampled_bound
#print axioms Introspection.ClaimFour.sampled_bound
#print axioms Introspection.Rows.adaptive_row_search
#print axioms Introspection.Cost.verification_cap
#print axioms Introspection.Cost.verification_expectation
#print axioms Introspection.Tapes.timeout

#check Introspection.Retry.corollary_one
#print axioms Introspection.Retry.corollary_one
#print axioms Introspection.Retry.retry_bound
#print axioms Introspection.Retry.retry_bound_expected
#print axioms Introspection.Retry.corollary_one_expected
#print axioms Introspection.Retry.corollary_one_simulated
#print axioms Introspection.Retry.roundSuccess_ge
#print axioms Introspection.Retry.roundsMean_le
#print axioms Introspection.Retry.retry_bound_uniform
#print axioms Introspection.Retry.corollary_one_uniform
#print axioms Introspection.Retry.roundsMean_id_le
#print axioms Introspection.Retry.roundsMean_sq_le
#check @Introspection.Script.Construction.unforgeable
#print axioms Introspection.Script.Construction.unforgeable
#print axioms Introspection.Script.Construction.unforgeable_exists
#print axioms Introspection.Script.Construction.step1
#print axioms Introspection.Script.Construction.step2
#print axioms Introspection.Script.Construction.step3
#print axioms Introspection.Script.Construction.simReduction_within
#print axioms Introspection.Script.Construction.botReduction_within
#print axioms Introspection.Script.Construction.sign_eq_some_iff
#print axioms Introspection.Script.Construction.sign_eq_none_iff
#print axioms Introspection.Script.Toy.forgerBound
#print axioms Introspection.Script.Toy.simulatable
#print axioms Introspection.Script.Toy.unforgeable

#check @Introspection.Script.AbstractRetryModel.compose
#print axioms Introspection.Script.AbstractRetryModel.compose_total
#print axioms Introspection.Script.AbstractRetryModel.compose
#print axioms Introspection.Script.Construction.rounds_dominated_decay
#print axioms Introspection.Script.Construction.step2_decay
#print axioms Introspection.Script.Construction.step1_stopped
#print axioms Introspection.Script.Construction.badUpto_bound
#print axioms Introspection.Script.Construction.badUpto_expected_bound
#print axioms Introspection.Script.Construction.badUpto_uniform_bound
#print axioms Introspection.Script.Construction.badUpto_expected_exp
#print axioms Introspection.Script.Construction.scriptRoundsMean_id_le
#print axioms Introspection.Script.Construction.scriptRoundsMean_sq_le
#print axioms Introspection.Script.Construction.scriptRoundsMeanExp_le
#check @Introspection.Script.Construction.unforgeable_expected
#print axioms Introspection.Script.Construction.unforgeable_expected
#check @Introspection.Script.Construction.unforgeable_uniform
#print axioms Introspection.Script.Construction.unforgeable_uniform
#check @Introspection.Script.Construction.retry_compose_assumed
#print axioms Introspection.Script.Construction.retry_compose_assumed
#check @Introspection.Script.Construction.retry_compose_budgeted
#print axioms Introspection.Script.Construction.retry_compose_budgeted
#print axioms Introspection.Script.RetrySanity.cap1_sign_success
#print axioms Introspection.Script.RetrySanity.cap1_sign_timeout
#print axioms Introspection.Script.RetrySanity.cap2_sign_retry_second
#print axioms Introspection.Script.RetrySanity.cap2_sign_timeout
#print axioms Introspection.Script.RetrySanity.cap1_timeout_can_win
#print axioms Introspection.Script.RetrySanity.cap2_timeout_can_win
#print axioms Introspection.Script.RetrySanity.cap1_timeout_can_lose
#print axioms Introspection.Script.RetrySanity.toy_unforgeable_cap1
#print axioms Introspection.Script.RetrySanity.toy_unforgeable_uniform
#print axioms Introspection.Script.RetrySanity.toy_uniform_bound_lt_top

#print axioms Introspection.Malleable.CommitReveal.advantage_le
#print axioms Introspection.Malleable.CommitReveal.advantage_le_of_injective
#print axioms Introspection.Malleable.CommitReveal.advantage_le_add_collision
#print axioms Introspection.Malleable.CommitReveal.advantage_le_paper

#print axioms Introspection.Malleable.HashChain.advantage_distinct_le
#print axioms Introspection.Malleable.HashChain.advantage_distinct_tight_le
#print axioms Introspection.Malleable.HashChain.advantage_le_of_injective
#print axioms Introspection.Malleable.HashChain.advantage_le_add_collision
#print axioms Introspection.Malleable.HashChain.advantage_le_add_choose
#print axioms Introspection.Malleable.HashChain.advantage_le_tight
#print axioms Introspection.Malleable.HashChain.not_chainDistinct_le
#print axioms Introspection.Malleable.HashChain.guesserRoot_advantage_ge
#print axioms Introspection.Malleable.HashChain.guesserLink_advantage_ge
#print axioms Introspection.Malleable.HashChain.example_twoLink_le
#print axioms Introspection.Malleable.HashChain.example_threeLink_le

#check @Introspection.Retry.corollary_one_unbounded
#print axioms Introspection.Retry.unboundedAdvantage_eq_tsum
#print axioms Introspection.Retry.tendsto_winWithinProb
#print axioms Introspection.Retry.retry_bound_unbounded
#print axioms Introspection.Retry.corollary_one_unbounded
#print axioms Introspection.Retry.limsup_retry_le
#print axioms Introspection.Retry.ideal_all_fail_tendsto_zero

#check @Introspection.Script.Construction.unforgeable_unbounded
#print axioms Introspection.Script.Construction.unboundedAdvantage_eq_tsum
#print axioms Introspection.Script.Construction.tendsto_advantageWithin
#print axioms Introspection.Script.Construction.unforgeable_unbounded
#print axioms Introspection.Script.Construction.limsup_advantage_le
#print axioms Introspection.Script.Construction.retry_compose_unbounded_budgeted
#print axioms Introspection.Script.Construction.ideal_all_fail_tendsto_zero

#check @Introspection.Script.HiddenConstruction.unforgeable_hiding_unbounded
#print axioms Introspection.Script.HiddenConstruction.swapOff_involutive
#print axioms Introspection.Script.HiddenConstruction.single_round_hiding_le
#print axioms Introspection.Script.HiddenConstruction.step2_decay_hiding
#print axioms Introspection.Script.HiddenConstruction.unforgeable_hiding_uniform_exact
#print axioms Introspection.Script.HiddenConstruction.unforgeable_hiding_uniform
#print axioms Introspection.Script.HiddenConstruction.unforgeable_hiding_unbounded
#print axioms Introspection.Script.HiddenConstruction.retry_compose_hiding_budgeted
#print axioms Introspection.Script.HiddenConstruction.retry_compose_hiding_unbounded_budgeted
#print axioms Introspection.Script.HiddenConstruction.ofConstruction_hidAdvantage_eq_zero
#print axioms Introspection.Script.HiddenToy.honest_verifies
#print axioms Introspection.Script.HiddenToy.forgerBound
#print axioms Introspection.Script.HiddenToy.simulatableVis
#print axioms Introspection.Script.HiddenToy.probingAdversary_hidAdvantage
#print axioms Introspection.Script.HiddenToy.unforgeable_hiding_unbounded_fixture

#check @Introspection.Script.PQSBInstantiation.SegWitParams.pqsb_segwit_end_to_end_unbounded
#check @Introspection.Script.PQSBInstantiation.LegacyParams.pqsb_legacy_end_to_end_unbounded
#print axioms Introspection.Script.PQSBInstantiation.bucketSecrets_injective
#print axioms Introspection.Script.PQSBInstantiation.bucketSecrets_guessBound
#print axioms Introspection.Script.PQSBInstantiation.advantage_raw_le_inj_add_collision
#print axioms Introspection.Script.PQSBInstantiation.unboundedAdvantage_raw_le_inj_add_collision
#print axioms Introspection.Script.PQSBInstantiation.SegWitParams.honest_verifies
#print axioms Introspection.Script.PQSBInstantiation.SegWitParams.simulatable
#print axioms Introspection.Script.PQSBInstantiation.SegWitParams.forgerBound
#print axioms Introspection.Script.PQSBInstantiation.SegWitParams.pqsb_segwit_end_to_end_finite
#print axioms Introspection.Script.PQSBInstantiation.SegWitParams.pqsb_segwit_end_to_end_unbounded
#print axioms Introspection.Script.PQSBInstantiation.LegacyParams.honest_verifies
#print axioms Introspection.Script.PQSBInstantiation.LegacyParams.variant_selections_fixed
#print axioms Introspection.Script.PQSBInstantiation.LegacyParams.simulatable
#print axioms Introspection.Script.PQSBInstantiation.LegacyParams.forgerBound
#print axioms Introspection.Script.PQSBInstantiation.LegacyParams.pqsb_legacy_end_to_end_finite
#print axioms Introspection.Script.PQSBInstantiation.LegacyParams.pqsb_legacy_end_to_end_unbounded
#print axioms Introspection.Script.PQSBInstantiation.SanityFixtures.segwitFixture_nontrivial
#print axioms Introspection.Script.PQSBInstantiation.SanityFixtures.legacyFixture_nontrivial
