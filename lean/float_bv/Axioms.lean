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

-- add_sub
#print axioms FloatBv.addSub_scale
#print axioms FloatBv.addSub_window
#print axioms FloatBv.addSub_align
#print axioms FloatBv.addSub_chain
#print axioms FloatBv.addSub_core
#print axioms FloatBv.addSub_subtractExponents
#print axioms FloatBv.addSub_limit
#print axioms FloatBv.addSub_distance
#print axioms FloatBv.addSub_sticky
#print axioms FloatBv.addSub_sum
#print axioms FloatBv.addSub_exp
#print axioms FloatBv.addSub_unpack_ok
#print axioms FloatBv.addSub_rounder_nonfinite
#print axioms FloatBv.addSub_finite_core
#print axioms FloatBv.addSubUFloat_spec
#print axioms FloatBv.addXSpec_scale
#print axioms FloatBv.addSub_spec
#print axioms FloatBv.addSub_fmt45_not_hlim
#print axioms FloatBv.addSub_G3
