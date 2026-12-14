/-
Module: Axiom audit

Every line of output must mention only `propext`, `Classical.choice` and
`Quot.sound`.  Run with

    lake build && lake env lean Axioms.lean
-/

import Floatbv

-- the magnitude order behind "this works due to the BIAS"
#print axioms Floatbv.scaledMag_lt_iff
#print axioms Floatbv.scaledMag_eq_iff
#print axioms Floatbv.decode_cmp
#print axioms Floatbv.rel_formula

-- classification
#print axioms Floatbv.exponentAllOnes_enc
#print axioms Floatbv.exponentAllZeros_enc
#print axioms Floatbv.fractionAllZeros_enc
#print axioms Floatbv.fIsNaN_enc
#print axioms Floatbv.fIsInfinity_enc
#print axioms Floatbv.fIsSignedInf_enc
#print axioms Floatbv.fIsZero_enc
#print axioms Floatbv.fIsNormal_enc
#print axioms Floatbv.decode_fNegate
#print axioms Floatbv.decode_fAbs

-- comparison
#print axioms Floatbv.relation_enc

-- rounding: the specification against the C++, and the parts of the rounder
#print axioms Floatbv.roundValCpp_eq_roundVal
#print axioms Floatbv.roundValCpp_away
#print axioms Floatbv.normalizationShift_enc
#print axioms Floatbv.stickyRightShift_enc
#print axioms Floatbv.denormalizationShift_enc
#print axioms Floatbv.fractionRoundingDecision_enc
#print axioms Floatbv.roundFraction_enc
#print axioms Floatbv.roundExponent_enc
#print axioms Floatbv.bias_enc
#print axioms Floatbv.pack_enc
#print axioms Floatbv.pipeline_correct

-- round_and_pack and build_constant
#print axioms Floatbv.roundAndPack_enc
#print axioms Floatbv.roundAndPack_correct
#print axioms Floatbv.fBuildConstant_enc

-- unpack
#print axioms Floatbv.unpack_enc

-- to_integer
#print axioms Floatbv.toInteger_enc
#print axioms Floatbv.toIntegerSpec_of_lt

-- round_to_integral
#print axioms Floatbv.roundToIntegral_enc
#print axioms Floatbv.roundIntegral_of_integral
#print axioms Floatbv.roundIntegral_special
#print axioms Floatbv.roundIntegral_big
#print axioms Floatbv.buildConstantF_enc

-- add_sub (add, sub)
#print axioms Floatbv.addSub_roundMag_sticky
#print axioms Floatbv.addSub_sticky_rel
#print axioms Floatbv.addSub_round_aligned
#print axioms Floatbv.addSub_value
#print axioms Floatbv.addSub_limitDistance_enc
#print axioms Floatbv.addSub_align_enc
#print axioms Floatbv.addSub_shift_enc
#print axioms Floatbv.addSub_sum_enc
#print axioms Floatbv.addSub_exp_enc
#print axioms Floatbv.addSub_flags_enc
#print axioms Floatbv.addSub_final
#print axioms Floatbv.addSubCore_enc
#print axioms Floatbv.addSub_decode_eq
#print axioms Floatbv.addSub_enc
#print axioms Floatbv.addSub_enc_ieee
#print axioms Floatbv.addSub_standard_formats
