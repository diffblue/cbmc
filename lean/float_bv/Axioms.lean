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
