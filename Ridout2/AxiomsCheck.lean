import Ridout2
import Ridout2.NegativeControls

/-! Dependencies of every named declaration, including definitions. -/

-- SmoothPart
#print axioms Ridout2.smoothPart
#print axioms Ridout2.cofactor
#print axioms Ridout2.smoothPart_pos
#print axioms Ridout2.smoothPart_eq_prod
#print axioms Ridout2.smoothPart_eq_filtered
#print axioms Ridout2.filter_le_factorization
#print axioms Ridout2.factorization_smoothPart
#print axioms Ridout2.smoothPart_dvd
#print axioms Ridout2.smoothPart_le
#print axioms Ridout2.smoothPart_mono
#print axioms Ridout2.smoothPart_mul
#print axioms Ridout2.primeFactors_smoothPart
#print axioms Ridout2.smoothPart_eq_one_of_disjoint
#print axioms Ridout2.smoothPart_base_gap
#print axioms Ridout2.smoothPart_eq_self_iff
#print axioms Ridout2.smoothPart_eq_self_of_primeFactors_subset
#print axioms Ridout2.smoothPart_pow
#print axioms Ridout2.cofactor_mul_smoothPart
#print axioms Ridout2.cofactor_pos
#print axioms Ridout2.primeFactors_cofactor
#print axioms Ridout2.places
#print axioms Ridout2.primeFact
#print axioms Ridout2.padic_int_le
#print axioms Ridout2.padic_int_eq
#print axioms Ridout2.prod_inv_prime_powers
#print axioms Ridout2.prod_padic_int_le
#print axioms Ridout2.prod_padic_int
#print axioms Ridout2.prod_padic_nat

-- CoverToRidout
#print axioms Ridout2.FixedBaseLowerBound
#print axioms Ridout2.DenominatorRidoutBound
#print axioms Ridout2.ReducedRidoutBound
#print axioms Ridout2.RidoutBound
#print axioms Ridout2.SUnitRidoutBound
#print axioms Ridout2.twosided_rhs_le
#print axioms Ridout2.eventually_small_negative_power
#print axioms Ridout2.placeProduct
#print axioms Ridout2.TwoPlaceCover
#print axioms Ridout2.placeProduct_eq
#print axioms Ridout2.slope_unique
#print axioms Ridout2.normalize_pair
#print axioms Ridout2.cover_gap
#print axioms Ridout2.failure_product_le
#print axioms Ridout2.height_comparison
#print axioms Ridout2.ridout_of_cover
#print axioms Ridout2.independent_supports
#print axioms Ridout2.reduced_ridout_of_ridout
#print axioms Ridout2.reduced_ridout_of_cover
#print axioms Ridout2.s_unit_of_ridout
#print axioms Ridout2.denominator_ridout_of_ridout
#print axioms Ridout2.fixed_base_of_denominator
#print axioms Ridout2.floor_approx_one
#print axioms Ridout2.fixedBaseExponent
#print axioms Ridout2.fixed_base_exponent_eq_one
#print axioms Ridout2.fixed_base_exponent_of_ridout

-- DigitBlocks
#print axioms Ridout2.baseDigit
#print axioms Ridout2.prefixDiff
#print axioms Ridout2.EqualBlocks
#print axioms Ridout2.prefixDiff_shift
#print axioms Ridout2.equal_blocks_error
#print axioms Ridout2.scaled_content_lt
#print axioms Ridout2.block_denominator_bounds
#print axioms Ridout2.prefixDiff_ne_zero
#print axioms Ridout2.cancel_block_power
#print axioms Ridout2.two_sided_blocks_pow
#print axioms Ridout2.block_pow_iff_logb
#print axioms Ridout2.two_sided_blocks_logb
#print axioms Ridout2.equal_blocks_length
#print axioms Ridout2.UniformPeriodicBlockBound
#print axioms Ridout2.uniform_periodic_of_ridout
#print axioms Ridout2.mixedRadixProd
#print axioms Ridout2.mixedRadixDigit
#print axioms Ridout2.ExtremeRun
#print axioms Ridout2.mixedRadixProd_succ
#print axioms Ridout2.mixedRadixProd_large
#print axioms Ridout2.mixed_run_identity
#print axioms Ridout2.mixed_run_error
#print axioms Ridout2.mixed_run_cofactor
#print axioms Ridout2.SmallCofactor
#print axioms Ridout2.mixed_radix_runs_of_denominator
#print axioms Ridout2.mixed_radix_runs
#print axioms Ridout2.mixedRadixProd_const
#print axioms Ridout2.extreme_runs
#print axioms Ridout2.zero_runs
#print axioms Ridout2.maximal_runs

-- NegativeControls
#print axioms Ridout2.rational_written_multiples
#print axioms Ridout2.nonzero_rational_fails
#print axioms Ridout2.zero_ridout
#print axioms Ridout2.rational_ridout_iff
#print axioms Ridout2.zero_fails_denominator
#print axioms Ridout2.zero_numerator_pitfall
#print axioms Ridout2.reversed_norm_fails
#print axioms Ridout2.nonprime_insert
#print axioms Ridout2.first_digit_check
#print axioms Ridout2.exponent_one_obstruction
#print axioms Ridout2.common_multiplier
#print axioms Ridout2.common_multiplier_le_one
#print axioms Ridout2.missing_cofactor_limit
#print axioms Ridout2.unbounded_radices_check
