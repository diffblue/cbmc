# Lean proof: the expression-level IEEE 754 encoding `float_bvt`

A machine-checked model of `src/solvers/floatbv/float_bv.cpp`, the
`exprt`-level twin of `float_utils.cpp`: instead of emitting literals it
builds bit-vector expressions that the SMT back end or `boolbvt` converts
later.  It is checked against the same IEEE specification as
[`../floatbv`](../floatbv) (`decode`, `FVal`, `relSpec`, the unpacked-value
specification; a path dependency, which builds on
[`../flattening`](../flattening); Lean core only, builds offline).

```bash
cd lean/float_bv && lake build           # warning-free
lake env lean Axioms.lean                # axiom audit
./check-citations.sh                     # where does each line citation point?
```

## What is proved

For every format `(f, e)` with `f ≥ 1`, `e ≥ 2`, and every operand of
`spec.width()` bits (`dec sp a` is the value its pattern denotes):

* the classification tests `isnan`, `isinf`, `isfinite`, `is_zero`,
  `isnormal`, `exponent_all_ones`, `exponent_all_zeros`,
  `fraction_all_zeros` and `sign_bit` are the corresponding properties of
  the value (`Proof/Classify.lean`);
* `abs` clears the sign and negation flips it (`abs_spec`,
  `negation_spec`);
* `relation(x, rel, y)` is IEEE comparison for `<`, `<=`, `=`, `>`, `>=`
  (`relation_spec`, the statement of `relation_enc` in `../floatbv`), and
  `is_equal` is IEEE equality (`Proof/Relation.lean`);
* `unpack` is exact: the flags are those of the value, and the fraction
  with its hidden bit times the power of two of the signed exponent is the
  value, as in `../floatbv/Floatbv/Spec/Unpacked.lean` (`unpack_spec`,
  `unpack_flags`, `unpack_fin`; `Proof/Unpack.lean`);
* `to_integer` truncates toward zero: for a finite operand whose integer
  part fits the destination width it returns that integer, negated for a
  negative operand and a signed destination, modulo `2^dest_width`
  (`toInteger_spec`, `Proof/ToInteger.lean`);
* `rounding_mode_bitst::get` is one-hot for the mode (`rmBits_get`);
* `round_to_integral` (with `round_up`) is IEEE roundToIntegral in the
  mode the rounding-mode operand holds: NaN and infinities are unchanged,
  a finite value is rounded to an integer, keeping its sign (`-0.3`
  rounds to `-0`), and a round up past the largest finite value is an
  infinity (`roundToIntegral_spec`, `Proof/RoundToIntegral.lean`;
  specification `rtiSpec`, `Spec/Integral.lean`).  The proof covers
  `|x| < 1` (`rti_lt1`), `1 ≤ |x| < 2^f` (`rti_ge1`, with the carry into
  the exponent field, `rti_arith`) and the values that are already
  integral (`spec_fixed`).

* the **rounder**: `rounder` (`normalization_shift`,
  `denormalization_shift`, `sticky_right_shift`,
  `fraction_rounding_decision`, `round_fraction`, `round_exponent`, `bias`,
  `add_bias`, `pack`) turns an unpacked float `src` into the packed result
  that decodes to the IEEE 754 rounding of the exact value `src` denotes
  (`rounder_spec`, `Proof/Rounder.lean`; `roundVal` of
  `../floatbv/Floatbv/Spec/Round.lean`), for every format, every mode and
  every fraction width `n ≥ 2` and exponent whose normalized value fits the
  extended exponent type (hypothesis `hfit`).  **Exception, finding G1:**
  `round_exponent` omits `round_to_away` from `overflow_to_inf`, so an
  overflow under round-to-away gives the largest finite value instead of
  infinity.  `rounder_spec` is stated for the actual behaviour
  (`roundValC`); `roundValC_eq_roundVal` shows that it is `roundVal` for
  every other mode and `roundValC_away_of_noOverflow` that it is `roundVal`
  under round-to-away when the result does not overflow
  (`roundValC_away_overflow` is the overflow case).  The parts have theorems
  of their own: `normalizationShift_spec` (the loop shifts out the leading
  zeros and the exponent delta counts them), `stickyLoop_spec`,
  `denormalizationShift_spec`, `frd_spec`, `roundFraction_spec`,
  `pack_spec`, `bias_pack_spec` and `finish_spec` (`round_exponent`,
  `bias` and `pack` together).  The arithmetic is in `Proof/RounderCore.lean`
  (the fraction and exponent after rounding, and when they overflow) and
  `Proof/RounderMag.lean` (they are `roundMag`).

* **`add_sub`** is IEEE 754 addition and subtraction (`addSub_spec`,
  `Proof/AddSub.lean`; the model is `Impl/AddSub.lean`: `subtract_exponents`,
  `limit_distance`, `add_sub`).  For operands of `spec.width()` bits that denote `a` and `b`, a
  rounding-mode operand of at least three bits holding the code of a mode `m`, and a format
  with `f + 3 < 2^address_bits(f + 3)` or `e ≤ address_bits(f + 3)` (hypothesis `hlim`;
  **finding G3**: otherwise the alignment distance is clamped one too early), the result
  decodes to `roundValC m` (the rounder's rounding, `roundVal` but for G1) of the exact `a + b`
  or `a - b` of `addSubSpec`: NaN if an operand is NaN, `inf - inf` is NaN, an infinity
  otherwise if an operand is one, and for finite operands the exact sum, with the sign of an
  exact zero sum `+0` (`-0` in roundTowardNegative) except that equal-signed zeros and
  `x + x`, `x - (-x)` keep the sign (§6.3, §6.1; `addSubSpec_*` check this reading of the
  specification).  The proof has three parts.  *Arithmetic* (`Proof/AddSubArith.lean`, no
  circuits): aligning the smaller operand with a sticky bit in its lowest place is either exact
  or leaves an odd sum within one unit of the exact one, and rounding the odd sum equals
  rounding the exact sum (`addSub_window`; `addSub_scale` is that `roundMag` does not depend on
  the unit; `addSub_align`, `addSub_core` put them together for the sum or difference of the
  magnitudes, signs included).  *Stages* (`Proof/AddSubCircuit.lean`): `subtract_exponents`,
  `limit_distance`, the shift distance, the stickied smaller operand and the signed sum with
  its absolute value are those numbers.  *Assembly* (`Proof/AddSub.lean`): the flags, the sign
  of the result and the operand swap, NaN and infinity passing through `rounder` whatever the
  fraction and exponent hold (`addSub_rounder_nonfinite`), `rounder_spec` for finite results
  (`addSubUFloat_spec`), and the unit of `unpack` against `FVal.toX` (`addXSpec_scale`).

## Not modelled

`mul`, `div`, `fma`, `conversion`, `from_signed_integer`,
`from_unsigned_integer`, the `convert` dispatcher, and
`float_approximation.cpp`.  `rounder_spec` is the theorem they are built
on; `add_sub` applies it.

## Specification

`../floatbv/Floatbv/Spec/Format.lean` (what a pattern denotes) and
`Spec/Round.lean`, reused as they are.  `Spec/ExprSem.lean` is the
meaning of the `exprt` operators; `Spec/Integral.lean` is `floorMag`, the
integer part of an exact value.

## Assumptions

* **C1** — operators evaluate as `boolbvt` converts them
  (`Spec/ExprSem.lean`, header and `AUDIT.md` section 3); the generic
  `irept` machinery is not modelled.
* **C2** — shift distances are below `2^31` (constant) and at most 64 bits
  wide (symbolic); beyond that finding F1 of `../flattening/AUDIT.md`
  applies.  `float_bv.cpp` stays far below both, except that the constant
  distances `2^stage` of `sticky_right_shift` need an exponent type of at
  most 29 bits (`AUDIT.md`, O4).
* **C3** — the rounding-mode operand is at least three bits wide, so that
  the five mode constants are distinct (`rmBits_get`), and holds one of
  the five modes.
* **C4** — `to_integer` of NaN and infinity is unspecified (undefined
  behaviour in C); the rounding-mode operand is not consulted
  (`AUDIT.md`, O1).
* **C5** — `extractbit_exprt` out of range is a fresh variable in
  `boolbvt`; every use in the modelled functions is in range.
