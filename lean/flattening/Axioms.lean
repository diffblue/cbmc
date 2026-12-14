/-
Module: Axiom audit

A proof that silently relies on `sorryAx` is no proof, so the headline
results are listed here and their axiom dependencies printed.  Every line of
output must mention only `propext`, `Classical.choice` and `Quot.sound`.

This file is deliberately not part of the `Flattening` library; run it with

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean

`.github/workflows/lean-proof.yaml` does that and fails if any other axiom
appears.
-/

import Flattening

-- the laws of `propt` have a model, so no theorem is vacuous
#print axioms Flattening.cnfProp
#print axioms Flattening.cnfProp_empty_local

-- composition
#print axioms Flattening.Encodes.seq
#print axioms Flattening.Encodes.bindQ
#print axioms Flattening.fresh_clauses

-- full adder and carry, both encodings
#print axioms Flattening.fullAdder_enc
#print axioms Flattening.carry_enc

-- adders, incrementer, negation, selection
#print axioms Flattening.adder_enc
#print axioms Flattening.carryOut_enc
#print axioms Flattening.addSub_enc
#print axioms Flattening.addSubLit_enc
#print axioms Flattening.select_enc
#print axioms Flattening.incrementer_enc
#print axioms Flattening.negate_enc
#print axioms Flattening.condNegate_enc
#print axioms Flattening.absoluteValue_enc
#print axioms Flattening.negateNoOverflow_enc
#print axioms Flattening.condNegateNoOverflow_enc
#print axioms Flattening.adderNoOverflow_unsigned_enc
#print axioms Flattening.overflowAdd_unsigned_enc
#print axioms Flattening.overflowSub_unsigned_enc

-- tests and equality
#print axioms Flattening.isZero_enc
#print axioms Flattening.isNotZero_enc
#print axioms Flattening.isAllOnes_enc
#print axioms Flattening.isOne_enc
#print axioms Flattening.isIntMin_enc
#print axioms Flattening.overflowNegate_enc
#print axioms Flattening.equal_enc
#print axioms Flattening.setEqualBv_enc

-- comparisons
#print axioms Flattening.chain_sound
#print axioms Flattening.chain_ext
#print axioms Flattening.firstComp_cases
#print axioms Flattening.ltUnsignedScan_enc
#print axioms Flattening.ltSignedCompact_enc
#print axioms Flattening.ltCarryStrict_enc
#print axioms Flattening.ltOrLe_enc
#print axioms Flattening.rel_enc

-- shifts
#print axioms Flattening.shiftConst_left_toNat
#print axioms Flattening.shiftConst_lright_toNat
#print axioms Flattening.shiftConst_aright
#print axioms Flattening.shiftBv_enc
#print axioms Flattening.encDist_eq_toNat
#print axioms Flattening.stageDistance_wraps

-- multipliers
#print axioms Flattening.plainMultiplier_enc
#print axioms Flattening.unsignedMultiplier_enc
#print axioms Flattening.signedMultiplier_enc
#print axioms Flattening.unsignedMultiplierNoOverflow_enc

-- dividers
#print axioms Flattening.dividerConstraints_enc
#print axioms Flattening.unsignedDivider_enc
#print axioms Flattening.signedDivider_enc

-- the static functions
#print axioms Flattening.toNat_buildConstant_int
#print axioms Flattening.toNat_zeroExtension
#print axioms Flattening.toInt_signExtension
#print axioms Flattening.toNat_concatenate
#print axioms Flattening.toNat_extract

-- signed overflow
#print axioms Flattening.overflowAdd_signed_enc
#print axioms Flattening.overflowSub_signed_enc
#print axioms Flattening.adderNoOverflow_signed_enc

-- saturating_add_sub
#print axioms Flattening.saturatingAddSub_unsigned_enc
#print axioms Flattening.saturatingAddSub_signed_enc

-- the barrel shifter: arithmetic right shift and rotations
#print axioms Flattening.shiftStages_rel
#print axioms Flattening.shiftConst_aright_toInt
#print axioms Flattening.shiftBv_aright_enc
#print axioms Flattening.shiftBv_rotl_enc
#print axioms Flattening.shiftBv_rotr_enc

-- address_bits (popcount's stages are not proved)
#print axioms Flattening.addressBits_spec
