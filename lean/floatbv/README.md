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
* `negate` and `abs` act on the value (`decode_fNegate`, `decode_fAbs`);
* `roundAndPack_correct` (`Proof/RoundAndPack.lean`): for every rounding
  mode, in every model of the constraints `round_and_pack` adds, the result
  is `roundValCpp` of the exact value of a finite input
  (`decodeBv sp σ (roundAndPack P sp mb u s).1 = roundValCpp sp rm (ufVal σ u)`),
  NaN gives a NaN and an infinity the infinity of its sign.  `roundValCpp`
  is IEEE 754 rounding (`roundVal`) with the C++ overflow rule:
  `roundValCpp_eq_roundVal` (equal for every mode but round-ties-to-away)
  and `roundValCpp_away` (under round-ties-to-away they differ exactly on
  overflow, where the C++ gives the largest finite value: finding G1).
  `roundAndPack_enc` is the same fact as an `Encodes` claim, so the
  rounder adds no constraint on its inputs.  Preconditions: the mode
  literals denote the mode (B3); fraction and exponent are not empty; a
  fraction of `n` bits and an exponent of `l` bits satisfy
  `n + 2^(l-1) ≤ 2^w + 1`, `w` the exponent width after `rounder`'s sign
  extension (`expWide_of_length`: then the subtraction in
  `normalization_shift` cannot overflow; the widths `mul`, `add_sub`,
  `conversion` and `from_*_integer` pass satisfy it for binary16/32/64/128,
  checked by hand, not proved for every caller and format); and the exponent widths fit the 64-bit `std::size_t` of the
  shifts.
* the parts of the rounder, each for all widths: `normalizationShift_enc`
  (the fraction is multiplied by `2^δ`, the exponent decreased by `δ`, and
  the top bit of a non-zero fraction is set), `stickyRightShift_enc`
  (floor of the shift, and the sticky bit is set iff a set bit is lost),
  `denormalizationShift_enc`, `fractionRoundingDecision_enc` (round up iff
  `roundUp` says so, from the lowest kept, the rounding and the sticky
  bit), `roundFraction_enc`, `roundExponent_enc`, `bias_enc`, `pack_enc`;
  the arithmetic that ties them to `roundMag` is in `Proof/RoundMath.lean`
  (`roundMag_normal`, `roundMag_subnormal`, `roundMag_scale`) and
  `Proof/RoundFinal.lean` (`pipeline_correct`).
* `fBuildConstant_enc` (`Proof/Constant.lean`): `build_constant` of an
  `ieee_float_valuet` in the normal form `unpack` produces decodes to its
  value `F * 2^(E - f)`, to NaN or to the infinity.

* `unpack_enc` (`Proof/Unpack.lean`): the flags of `unpack(src)` are the
  classification of the decoded value, the fraction has `f + 1` bits with
  the hidden bit set iff the pattern is normal, the exponent has `e` bits,
  and `XVal.Same (ufVal σ u) ((decodeBv sp σ src).toX sp)`.
* `toInteger_enc` (`Proof/ToInteger.lean`): `to_integer` (under its
  `round_to_zero` precondition) returns the value truncated toward zero,
  negated for a negative sign if signed, modulo `2^dest_width`
  (`toIntegerSpec`, `Spec/ToInteger.lean`).  A magnitude of
  `2^max(f+1, dest)` or more gives `0` (finding G2 in `AUDIT.md`); NaN and
  infinity give `0`; unsigned conversion of a negative float gives the
  magnitude.  Needs the shift distance to fit in `std::size_t` (assumption B4).
* `roundToIntegral_enc` (`Proof/RoundIntegral.lean`): `round_to_integral`
  is IEEE `roundToIntegral` (`roundIntegral`, `Spec/Integral.lean`) in the
  mode the mode literals denote, for every format: NaN, infinities, zeros
  and magnitudes of `2^f` or more stay (`roundIntegral_special`,
  `roundIntegral_big`), the rest are rounded to an integer, with overflow
  to infinity in formats so small that `2^f` is not finite.  It models
  `round_up` and `build_constant` (of `1` and `0.5`, `Proof/BuildConst.lean`).

## Modelled, not yet proved

`sub_bias` (`Impl/Unpack.lean`).  The specification of the rounder,
`roundVal` (`Spec/Round.lean`), was checked against IEEE 754-2019 §4.3
and §7.4 and needed no change; it is now written as `roundValWith
overflowToInf`, so that `roundValCpp` is `roundValWith overflowToInfCpp`.

## Not modelled

`add_sub`, `mul`, `div`, `rem`, `fma`, `conversion`, `from_signed_integer`,
`from_unsigned_integer`, `set_rounding_mode`, and all of `float_bv.cpp` (the
`exprt`-level twin of `float_utils.cpp`) and `float_approximation.cpp`.

## Specification

`Spec/Format.lean`: a pattern of `f + e + 1` bits denotes NaN, `±inf`, or
`(-1)^s * N * 2^(1 - bias - f)`, with `N` the *scaled magnitude*: the
fraction field for exponent field 0, `(2^f + F) * 2^(E - 1)` otherwise.
IEEE comparison is `FVal.flt`, `FVal.feq`, `FVal.fle`.

## Assumptions

* **B1** — the assumptions A1–A5 of `../flattening` (the `propt` laws).
* **B2** — `x86_extended` is false (`float_utilst` does not support it).
* **B4** — the barrel shifter's distance has at most 64 bits (`std::size_t`
  wraps at 64 stages): `max e (address_bits n + 1) ≤ 64` for `to_integer`,
  `max e (address_bits f) + 2 ≤ 64` for `round_to_integral`.
* **B3** — the rounding-mode literals are one-hot for the mode in force
  (`ModeBits.Denotes`); `set_rounding_mode` ensures that for the five
  values of `__CPROVER_rounding_mode`, and is not modelled.

## Multiplication

`mul_enc` (`Proof/Mul.lean`): `float_utilst::mul` returns the pattern of
`mulSpec sp rm a b` (`Spec/Mul.lean`): the rounding (`roundValCpp`, so with
finding G1) of the exact product `xMul` of the values `a`, `b` the operands
denote.  `xMul` is IEEE 754 §6.1/§6.3/§7.2: NaN if an operand is NaN or
`0 * inf` is formed, an infinity of the XOR of the signs if an operand is an
infinity and the other is not a zero, and otherwise the exact product with
the XOR of the signs, also for zeros.  `mulSpec_eq_roundVal`: outside
round-ties-to-away this is IEEE `roundVal`.  Preconditions: the operands are
patterns of the format, the mode literals denote the mode (B3),
`f < 2^e` (true of every IEEE interchange format; it makes the exponent of
the double-width product fit the width the rounder works with, `mul_expWide`)
and `max e (address_bits f) + 4 ≤ 64` (B4).  The double-width fraction is
exact (`mul_frac_val`), the exponent sum does not wrap (`mul_exp_val`), and
`ExEq`/`roundValCpp_exeq` say that equal exact values round equally.  This
supersedes the mention of `mul` under "Not modelled" above.

## Division

`div_enc` (`Proof/Div.lean`): `float_utilst::div` returns the pattern of
`divSpec sp rm a b` (`Spec/Div.lean`), IEEE 754 §6.1/§6.3/§7.2/§7.3/§4.3: NaN
if an operand is NaN, for `0/0` and for `inf/inf`; an infinity of the XOR of
the signs for `x/0` with `x` non-zero (including `inf/0`) and for `inf/x`; a
zero of the XOR of the signs for `x/inf` and `0/x`; otherwise the rounding
(`roundValCpp`, so with finding G1) of the exact quotient of the operands.
Preconditions: the operands are patterns of the format, the mode literals
denote the mode (B3), and `max e (address_bits f) + 5 ≤ 64` (B4).  No
`f < 2^e`: the exponent of the normalised dividend is extended to
`max(e, address_bits f) + 2` bits, which is enough for every format.

The exact quotient of two finite values is rational, so rounding is stated
for a quotient `N / D * 2^X` (`roundMagQ0`, `roundMagQ`, `roundValQ`);
`roundMagQ0_one` says that for `D = 1` it is `roundMag`, `roundMagQ0_eq` that
it depends only on the value of the rational, `roundMagQ_of_le` that the
scaling `roundMagQ` uses for `D > N` does not matter.  The arithmetic lemma
the circuit rests on is independent of any circuit: `div_roundMag`, the
quotient `q = A / B` of naturals with `2^(f+1) ≤ q` and a sticky bit for a
non-zero remainder (`M = 2 q + st`, exponent one lower) rounds like the exact
quotient `A / B`.  The circuit divides the normalised dividend, shifted up by
`f + 2` bits, by the divisor, so `q ≥ 2^(f+1)` holds whenever both operands
are non-zero finite (`div_value_fin`); a zero dividend gives a zero fraction,
an infinite divisor is forced to zero (`force_zero`), and a zero divisor is
handled by the flags (the divider's output is unconstrained then and
ignored).  This supersedes the mention of `div` under "Not modelled" above.

