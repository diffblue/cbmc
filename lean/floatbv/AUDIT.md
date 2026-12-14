# Audit: `src/solvers/floatbv/float_utils.cpp` ↔ `lean/floatbv`

Line numbers are this file's own last commit; `check-citations.sh` prints
each citation with the line it points at.  Technique (A) of
[`LEAN-FOR-EBMC.md`](https://github.com/diffblue/hw-cbmc/blob/main/doc/LEAN-FOR-EBMC.md).

## 1. Findings

### G1 — Overflow in round-ties-to-away rounds to the largest finite value, not to infinity

```cpp
// float_utils.cpp:1433
    literalt overflow_to_inf=
      prop.lor(rounding_mode_bits.round_to_even,
      prop.lor(prop.land(rounding_mode_bits.round_to_plus_inf,
                         !result.sign),
               prop.land(rounding_mode_bits.round_to_minus_inf,
                         result.sign)));
```

`round_to_away` is missing, so under `ROUND_TO_AWAY` an overflow becomes
`±FLT_MAX`.  IEEE 754 §7.4 carries every overflow to infinity under both
round-to-nearest modes, and so does CBMC's own constant folder
(`ieee_floatt`, `ieee_float.cpp:919-921`), so symbolic and constant results
disagree.  `float_bv.cpp:1675` has the same omission.  Reproducer
(`VERIFICATION FAILED` with `y = 3.402823e+38f`, with SAT and with `--smt2`):

```c
#include <float.h>
int main()
{
  __CPROVER_rounding_mode = 4; // ROUND_TO_AWAY
  float x, z;
  __CPROVER_assume(x >= FLT_MAX && x <= FLT_MAX);
  __CPROVER_assume(z >= 2.0f && z <= 2.0f);
  float y = x * z;
  __CPROVER_assert(__CPROVER_isinff(y), "overflow gives infinity");
}
```

The specification `overflowToInf` (`Spec/Round.lean`) is IEEE's; the model
`roundExponent` (`Impl/Rounder.lean`) keeps the C++ behaviour.
`roundAndPack_correct` is therefore stated for `roundValCpp`, which is
`roundVal` with `overflowToInfCpp` (the C++ rule) in place of
`overflowToInf`; `roundValCpp_eq_roundVal` and `roundValCpp_away` say that
the two agree except on overflow under `ROUND_TO_AWAY`.

### G2 — `to_integer` gives 0, not the low bits, for magnitudes of 2^max(f+1, dest) or more

`float_utilst::to_integer` shifts a `max(f+1, dest_width)`-bit fraction
right by `n - 1 - exponent`, computed modulo `2^distance_width`; an
exponent above `n - 1` makes the distance huge, the shift empties the
vector, and the result is `0`.  The constant folder (`ieee_floatt`)
returns the low bits instead, so symbolic and constant results disagree.
The conversion is undefined in C for these values.  Reproducer (the
assertion fails symbolically, `c == 0` holds; with the constant `x` it
succeeds, because the folder gives `2`):

```c
int main()
{
  float x;
  __CPROVER_assume(x >= 16777218.0f && x <= 16777218.0f); // 2^24 + 2
  unsigned char c = (unsigned char)x;
  __CPROVER_assert(c == 2, "low byte of the truncated value");
}
```

All symbolic back ends agree on `c != 2` (plain, `--smt2`, `--z3`), and
`--conversion-check` reports the conversion as an overflow, so this is an
inconsistency with the constant folder for an undefined conversion, not a
wrong verdict on a defined program; no KNOWNBUG test was added.

`toIntegerSpec` (`Spec/ToInteger.lean`) states the actual behaviour;
`toIntegerSpec_of_lt` the in-range one.

### G3 — `limit_distance` caps the alignment shift too low when `f + 3` is a power of two

`float_utilst::add_sub` shifts the smaller operand right by the exponent
difference, limited by `limit_distance(distance, spec.f+3)` to
`2^nb - 1` with `nb = address_bits(f+3)` (`float_utils.cpp:505`).  The
comment says that shifting more than `f+3` bits is unnecessary; that holds
only if `2^nb - 1 ≥ f + 3`, i.e. unless `f + 3 = 2^nb`.  Otherwise (`f` =
1, 5, 13, 29, 61, 125, …) the cap is `f + 2`, and for an exponent difference above
it the shift is `f + 2` instead of the true distance, so the bits that the true
shift would have lost beyond that are not in the sticky bit.  Example (f = 1):
`fraction2 = 0b10`, padded `0b10000`, true distance 4 gives the exact value
`1` unit of the guard position; the capped shift by 3 gives `2` with the
sticky bit clear, which is exactly the rounding tie.  Round-to-nearest
(`ROUND_TO_EVEN`, `ROUND_TO_AWAY`; the directed modes are unaffected)
then rounds the sum one ulp the wrong way.  A brute-force search over every
operand pair of
(f, e) = (1, 3), (1, 4), (5, 4) finds the failures (and none for (1, 2), (2, 3),
(2, 4), (3, 3), (4, 4), (5, 2), (5, 3), where the exponent range is too small
to exceed the cap or `f + 3` is not a power of two).  No format reachable from
C has such an `f` (half 10, bfloat16 7, single 23, double 52, quad 112), so
there is no C reproducer; SMT-LIB `FloatingPoint` sorts have arbitrary
sizes, and CBMC's `smt2_solver` (bit-blasting through `float_utilst`)
disagrees with Z3 and with CBMC's constant folder `ieee_floatt`:

```smt2
; (f, e) = (1, 3): 3/8 + (-4) = -3.625, which rounds to -4 in RNE
(set-logic QF_FP)
(declare-const x (_ FloatingPoint 3 2))
(declare-const y (_ FloatingPoint 3 2))
(assert (= x (fp #b0 #b001 #b1)))   ; 0.375
(assert (= y (fp #b1 #b101 #b0)))   ; -4
(assert (= (fp.add RNE x y) (fp #b1 #b100 #b1)))  ; -3
(check-sat)
```

`smt2_solver` answers `sat` (the circuit computes `-3`), and `unsat` for
`(= (fp.add RNE x y) (fp #b1 #b101 #b0))` (`-4`); Z3 gives the opposite and
`ieee_floatt` (from the packed patterns `00011` + `11010`, rounding to even)
gives `-4`.  `RNA` fails likewise, `RTP`, `RTN`, `RTZ` do not.  This is an
inconsistency between the circuit and the constant folder, not reachable
with C types.

`addSub_enc` assumes `AddSubDistPat` (`f + 3` is not a power of two, or the
exponent difference is below `2^nb`); `AddSubDistOK` and `addSub_value`
(`Proof/AddSubValue.lean`) show that it is all the proof uses.

### Notes

* In `normalization_shift`, `fraction.size() < max_distance` is never
  true: `max_distance = 2^(address_bits(n) - 1)` is less than `n` for
  `n ≥ 2` and equal to it for `n = 1`.  The zero extension is dead code.
* `fraction_rounding_decision` allocates a fresh variable for the
  "no mode" case on every call, used only if no mode literal is true.
* `round_and_pack` needs the exponent of its input to be wide enough for
  the left shift in `normalization_shift` (`ExpWide`, implied by
  `expWide_of_length`): with a fraction of `n` bits and an exponent of `l`
  bits, `n + 2^(l-1) ≤ 2^w + 1` for the width `w` after `rounder`'s sign
  extension.  The callers' widths meet it for the standard formats; no
  caller was found that violates it.
* `roundVal`/`roundMag` (`Spec/Round.lean`) were checked against IEEE
  754-2019 §4.3 (the five rounding-direction attributes) and §7.4
  (overflow); they needed no change.

## 2. Mapping

| C++ | Model | Theorem |
|---|---|---|
| `build_constant`, `float_utils.cpp:149` | `fBuildConstant`, `constU` (`Impl/Constant`) | `fBuildConstant_enc` (`Proof/Constant`) |
| `is_normal`, `float_utils.cpp:339` | `fIsNormal` (`Impl/Classify`) | `fIsNormal_enc` (`Proof/Fields`) |
| `negate`, `abs`, `float_utils.cpp:833`, `float_utils.cpp:842` | `fNegate`, `fAbs` | `decode_fNegate`, `decode_fAbs` |
| `relation`, `float_utils.cpp:853` | `relation`, `relationBase` | `relation_enc` (`Proof/Relation`) |
| `is_zero`, `float_utils.cpp:938` | `fIsZero` | `fIsZero_enc` |
| `is_plus_inf`, `is_minus_inf`, `float_utils.cpp:947`, `float_utils.cpp:975` | `fIsSignedInf` | `fIsSignedInf_enc` |
| `is_infinity`, `float_utils.cpp:956` | `fIsInfinity` | `fIsInfinity_enc` |
| `get_exponent`, `get_fraction`, `float_utils.cpp:964`, `float_utils.cpp:970` | `getExponent`, `getFraction` | — |
| `is_NaN`, `float_utils.cpp:984` | `fIsNaN` | `fIsNaN_enc` |
| `exponent_all_ones`, `exponent_all_zeros`, `fraction_all_zeros`, `float_utils.cpp:990`, `float_utils.cpp:1003`, `float_utils.cpp:1016` | `exponentAllOnes`, `exponentAllZeros`, `fractionAllZeros` | the matching `_enc` |
| `to_integer`, `to_signed_integer`, `to_unsigned_integer`, `float_utils.cpp:80` | `toInteger`, `toIntegerFrom` (`Impl/ToInteger`) | `toInteger_enc` (`Proof/ToInteger`) (G2) |
| `build_constant`, `float_utils.cpp:149` | `buildConstantF` (`Impl/RoundToIntegral`) | `buildConstantF_enc` (`Proof/BuildConst`, finite values) |
| `round_up`, `float_utils.cpp:162` | `roundUpLit` | `roundUpLit_enc` (`Proof/RtiCircuit`) |
| `round_to_integral`, `float_utils.cpp:187` | `roundToIntegral`, `roundToIntegralMain`, `lowMaskLoop`, `bitsLoop`, `maskedLoop` | `roundToIntegral_enc` (`Proof/RoundIntegral`) |
| `normalization_shift`, `float_utils.cpp:1026` | `normalizationShift`, `normStages` (`Impl/Rounder`) | `normalizationShift_enc`, `normStages_enc` (`Proof/Normalize`) |
| `denormalization_shift`, `float_utils.cpp:1124` | `denormalizationShift` | `denormalizationShift_enc` |
| `rounder`, `round_and_pack`, `float_utils.cpp:1192`, `float_utils.cpp:1230` | `rounder`, `roundAndPack` | `roundAndPack_enc`, `roundAndPack_correct` (`Proof/RoundAndPack`) (G1) |
| `fraction_rounding_decision`, `float_utils.cpp:1236` | `fractionRoundingDecision` | `fractionRoundingDecision_enc` (`Proof/Rounder`) |
| `round_fraction`, `float_utils.cpp:1300` | `roundFraction` | `roundFraction_enc` |
| `round_exponent`, `float_utils.cpp:1403` | `roundExponent` | `roundExponent_enc` (G1: `overflowToInfCpp`) |
| `bias`, `add_bias`, `sub_bias`, `float_utils.cpp:1466`, `float_utils.cpp:1496`, `float_utils.cpp:1505` | `bias`, `addBias`, `subBias` (`Impl/Unpack`) | `bias_enc` (`Proof/Pack`); `sub_bias` — |
| `unpack`, `float_utils.cpp:1514` | `unpack` | `unpack_enc` (`Proof/Unpack`) |
| `pack`, `float_utils.cpp:1543` | `pack` | `pack_enc` (`Proof/Pack`) |
| `sticky_right_shift`, `float_utils.cpp:1588` | `stickyRightShift` | `stickyRightShift_enc` (`Proof/Normalize`) |
| `subtract_exponents`, `float_utils.cpp:347` | `subtractExponents` (`Impl/AddSub`) | `addSub_subtractExponents_enc` (`Proof/AddSubAlign`) |
| `add_sub`, `add`, `sub`, `float_utils.cpp:363`, `float_utils.h:126` | `addSub`, `addSubCore`, `addSubAlign`, `addSubShiftStage`, `addSubFlags` | `addSub_enc`, `addSub_enc_ieee` (`Proof/AddSub`); stages `addSub_align_enc`, `addSub_shift_enc`, `addSub_sum_enc`, `addSub_exp_enc`, `addSub_flags_enc`; `addSub_value`, `addSub_round_aligned` (G3) |
| `limit_distance`, `float_utils.cpp:505` | `limitDistance` | `addSub_limitDistance_enc` (`Proof/AddSubAlign`) (G3) |

Where C++ leaves the order of nested call arguments unspecified, the model
evaluates left to right; no theorem depends on it.
