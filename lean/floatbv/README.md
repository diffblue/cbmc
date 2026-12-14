# Lean proof: the IEEE 754 bit-blaster `float_utilst`

A machine-checked model of `src/solvers/floatbv/float_utils.cpp`, the
floating-point encoding that `boolbvt` uses, built on the model of
`bv_utilst` in [`../flattening`](../flattening) (a path dependency; Lean
core only, builds offline).

```bash
cd lean/floatbv && lake build            # warning-free
lake env lean Axioms.lean                # axiom audit
./check-citations.sh                     # where does each line citation point?
```

## What is proved so far

For every format `(f, e)` with `f ≥ 1`, `e ≥ 2`:

* `relation_enc`: `relation(x, rel, y)` is IEEE comparison of the values
  for `<`, `<=`, `=`, `>`, `>=`: NaN is unordered, `+0 = -0`, and
  `-inf < finite < +inf`.  The C++ compares the patterns as unsigned
  numbers; `scaledMag_lt_iff` is the fact that makes that sound: below the
  sign bit, the order of patterns is the order of magnitudes, infinity
  included.
* the classification tests `is_NaN`, `is_infinity`, `is_plus_inf`,
  `is_minus_inf`, `is_zero`, `is_normal`, `exponent_all_ones`,
  `exponent_all_zeros`, `fraction_all_zeros` (`Proof/Fields.lean`);
* `negate` and `abs` act on the value (`decode_fNegate`, `decode_fAbs`).

## Modelled, not yet proved

`unpack`, `bias`, `pack` (`Impl/Unpack.lean`) and the rounder:
`normalization_shift`, `denormalization_shift`, `sticky_right_shift`,
`fraction_rounding_decision`, `round_fraction`, `round_exponent`,
`rounder`, `round_and_pack` (`Impl/Rounder.lean`).  The specification they
are to meet is `roundVal` (`Spec/Round.lean`), IEEE 754 rounding of an
exact value, with the meaning of an unpacked float in `Spec/Unpacked.lean`.

## Not modelled

`add_sub`, `mul`, `div`, `rem`, `fma`, `conversion`, `from_signed_integer`,
`from_unsigned_integer`, `to_integer`, `round_to_integral`,
`build_constant`, `set_rounding_mode`, and `float_approximation.cpp`.  The
`exprt`-level twin of `float_utils.cpp`, `float_bv.cpp`, is in
[`../float_bv`](../float_bv).

## Specification

`Spec/Format.lean`: a pattern of `f + e + 1` bits denotes NaN, `±inf`, or
`(-1)^s * N * 2^(1 - bias - f)`, with `N` the *scaled magnitude*: the
fraction field for exponent field 0, `(2^f + F) * 2^(E - 1)` otherwise.
IEEE comparison is `FVal.flt`, `FVal.feq`, `FVal.fle`.

## Assumptions

* **B1** — the assumptions A1–A5 of `../flattening` (the `propt` laws).
* **B2** — `x86_extended` is false (`float_utilst` does not support it).
* **B3** — the rounding-mode literals are one-hot for the mode in force
  (`ModeBits.Denotes`); `set_rounding_mode` ensures that for the five
  values of `__CPROVER_rounding_mode`, and is not modelled.
