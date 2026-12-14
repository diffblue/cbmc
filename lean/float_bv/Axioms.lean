/-
Module: Axiom audit

Every line of output must mention only `propext`, `Classical.choice` and
`Quot.sound`.  Run with

    lake build && lake env lean Axioms.lean
-/

import FloatBv

#print axioms FloatBv.BV.wf_ofNat
#print axioms FloatBv.BV.wf_ofInt
