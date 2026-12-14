/-
Module: Axiom audit

Every line of output must mention only `propext`, `Classical.choice` and
`Quot.sound`.  Run with

    lake build && lake env lean Axioms.lean
-/

import FloatBv

-- classification
#print axioms FloatBv.isnan_spec
#print axioms FloatBv.isinf_spec
#print axioms FloatBv.isfinite_spec
#print axioms FloatBv.isZero_spec
#print axioms FloatBv.isnormal_eq
#print axioms FloatBv.exponentAllOnes_eq
#print axioms FloatBv.exponentAllZeros_eq
#print axioms FloatBv.fractionAllZeros_eq
#print axioms FloatBv.signBit_spec
#print axioms FloatBv.abs_spec
#print axioms FloatBv.negation_spec
#print axioms FloatBv.rmBits_get

-- comparison
#print axioms FloatBv.relation_spec
#print axioms FloatBv.isEqual_spec

-- unpack
#print axioms FloatBv.unpack_spec
#print axioms FloatBv.unpack_flags
#print axioms FloatBv.unpack_fin

-- float to integer
#print axioms FloatBv.addressBits_spec
#print axioms FloatBv.toInteger_spec

-- round to integral
#print axioms FloatBv.roundToIntegral_spec
#print axioms FloatBv.rti_lt1
#print axioms FloatBv.rti_ge1
#print axioms FloatBv.spec_fixed
#print axioms FloatBv.rti_arith
#print axioms FloatBv.roundUpB_lt1
#print axioms FloatBv.roundUpB_ge1

-- the rounder
#print axioms FloatBv.normLoop_spec
#print axioms FloatBv.normalizationShift_spec
#print axioms FloatBv.stickyLoop_spec
#print axioms FloatBv.denormalizationShift_spec
#print axioms FloatBv.frd_spec
#print axioms FloatBv.roundFraction_spec
#print axioms FloatBv.pack_spec
#print axioms FloatBv.bias_pack_spec
#print axioms FloatBv.finish_spec
#print axioms FloatBv.layer1
#print axioms FloatBv.layer2
#print axioms FloatBv.rounder_spec
#print axioms FloatBv.roundValC_eq_roundVal
#print axioms FloatBv.roundValC_away_of_noOverflow
#print axioms FloatBv.roundValC_away_overflow

-- mul
#print axioms FloatBv.mul_spec
#print axioms FloatBv.mul_val
#print axioms FloatBv.mul_roundMag_scale
#print axioms FloatBv.mul_exponent

-- div
#print axioms FloatBv.div_spec
#print axioms FloatBv.div_val
#print axioms FloatBv.div_fin_fin
#print axioms FloatBv.div_core
#print axioms FloatBv.div_ratMag_one
#print axioms FloatBv.div_ratMag_scale
#print axioms FloatBv.div_up_eq
#print axioms FloatBv.div_round_scale
#print axioms FloatBv.div_flog2_scale
#print axioms FloatBv.div_flog2_eq
#print axioms FloatBv.div_norm_spec
#print axioms FloatBv.divFrac_spec
#print axioms FloatBv.divExp_toInt
#print axioms FloatBv.div_unpacked_facts
