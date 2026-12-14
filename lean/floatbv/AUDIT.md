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
| `normalization_shift`, `float_utils.cpp:1026` | `normalizationShift`, `normStages` (`Impl/Rounder`) | `normalizationShift_enc`, `normStages_enc` (`Proof/Normalize`) |
| `denormalization_shift`, `float_utils.cpp:1124` | `denormalizationShift` | `denormalizationShift_enc` |
| `rounder`, `round_and_pack`, `float_utils.cpp:1192`, `float_utils.cpp:1230` | `rounder`, `roundAndPack` | `roundAndPack_enc`, `roundAndPack_correct` (`Proof/RoundAndPack`) (G1) |
| `fraction_rounding_decision`, `float_utils.cpp:1236` | `fractionRoundingDecision` | `fractionRoundingDecision_enc` (`Proof/Rounder`) |
| `round_fraction`, `float_utils.cpp:1300` | `roundFraction` | `roundFraction_enc` |
| `round_exponent`, `float_utils.cpp:1403` | `roundExponent` | `roundExponent_enc` (G1: `overflowToInfCpp`) |
| `bias`, `add_bias`, `sub_bias`, `float_utils.cpp:1466`, `float_utils.cpp:1496`, `float_utils.cpp:1505` | `bias`, `addBias`, `subBias` (`Impl/Unpack`) | `bias_enc` (`Proof/Pack`); `sub_bias` — |
| `unpack`, `float_utils.cpp:1514` | `unpack` | — |
| `pack`, `float_utils.cpp:1543` | `pack` | `pack_enc` (`Proof/Pack`) |
| `sticky_right_shift`, `float_utils.cpp:1588` | `stickyRightShift` | `stickyRightShift_enc` (`Proof/Normalize`) |

Where C++ leaves the order of nested call arguments unspecified, the model
evaluates left to right; no theorem depends on it.
