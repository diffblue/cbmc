# Audit: `src/solvers/floatbv/float_bv.cpp` ↔ `lean/float_bv`

Line numbers are this file's own last commit; `check-citations.sh` prints
each citation with the line it points at.  Technique (A) of
[`LEAN-FOR-EBMC.md`](https://github.com/diffblue/hw-cbmc/blob/main/doc/LEAN-FOR-EBMC.md).

## 1. Findings

### G1 — Overflow in round-ties-to-away rounds to the largest finite value, not to infinity

```cpp
// float_bv.cpp:1736
    const or_exprt overflow_to_inf(
      rounding_mode_bits.round_to_even,
      or_exprt(
        and_exprt(rounding_mode_bits.round_to_plus_inf, not_exprt(result.sign)),
        and_exprt(rounding_mode_bits.round_to_minus_inf, result.sign)));
```

`round_to_away` is missing from `overflow_to_inf`, so under `ROUND_TO_AWAY`
an overflow in `rounder` (hence in `add_sub`, `mul`, `div`, `fma` and the
conversions) becomes `±FLT_MAX`.  IEEE 754 §7.4 carries every overflow to
infinity under both round-to-nearest modes, and so does CBMC's own constant
folder (`ieee_floatt`, `ieee_float.cpp:919-921`).  This is the same defect
as G1 of `../floatbv/AUDIT.md` (`float_utils.cpp`); the Lean statement is
`rounder_spec` (`Proof/Rounder.lean`), which is about the actual behaviour
(`roundValC`), together with `roundValC_eq_roundVal` (equal to
IEEE `roundVal` for every mode but `away`), `roundValC_away_of_noOverflow`
(equal when the result does not overflow) and `roundValC_away_overflow`
(on overflow the actual result is the largest finite value, IEEE says
infinity).  Reproducer, checked with the in-tree `cbmc` (`VERIFICATION
FAILED` with `y = 3.402823e+38f` with the SAT back end, with `--z3` and with
`--smt2`; the last two build the float operations with `float_bvt`):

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

### G3 — `add_sub` clamps the alignment distance one bit too early when `f + 3` is a power of two

```cpp
// float_bv.cpp:867
exprt float_bvt::limit_distance(const exprt &dist, mp_integer limit)
{
  std::size_t nb_bits = address_bits(limit);
  ...
  return if_exprt(
    upper_bits_zero,
    lower_bits,
    unsignedbv_typet(nb_bits).largest_expr());
```

`add_sub` calls `limit_distance(distance, spec.f + 3)` ("shifting more than f+3 bits is
unnecessary") and the clamped distance is `2^nb_bits - 1` with `nb_bits = address_bits(f + 3)`,
the least `nb` with `2^nb ≥ f + 3`.  When `f + 3 = 2^nb` the clamp is `f + 2`, and a smaller
operand that is `f + 3` or more binary places below the larger one is shifted only `f + 2`
places.  Its two top bits then survive instead of one sticky bit, so the aligned sum is up to
two units of the guard position away from the exact sum, and under subtraction (the sum drops
below a power of two, where the rounding position moves down one place) round-to-nearest
rounds it to the wrong neighbour.  The clamp is only reached when the exponent field is wider
than `nb` (otherwise the distance has at most `nb` bits and is never clamped), so the formats
affected are those with `f + 3 = 2^nb` and `e > nb`: `f = 1` with `e ≥ 3`, `f = 5` with
`e ≥ 4`, `f = 13` with `e ≥ 5`, `f = 29`, `f = 61`, ...  None of the IEEE interchange formats
is among them (`f` = 10, 23, 52, 112 and bfloat16's 7).  `float_utils.cpp` has the same clamp
(`float_utilst::limit_distance`, `float_utils.cpp:505`), and so the same defect; the Lean
package `../floatbv` does not model `add_sub`.

`addSub_spec` carries the hypothesis `hlim` (`f + 3 < 2^address_bits(f + 3)` or
`e ≤ address_bits(f + 3)`), which excludes exactly these formats, and
`addSub_fmt45_not_hlim`, `addSub_G3` (`Proof/AddSub.lean`) show that `hlim` fails for
`__CPROVER_floatbv[10][5]` and that the model computes `126` where the correct result is
`128`.  Reproducer, checked with the in-tree `cbmc` (`VERIFICATION FAILED` with `z = 126.0` with
the SAT back end, with `--z3` and with `--smt2`), while the constant folder (the same
expression with constant operands) gives `128`:

```c
typedef __CPROVER_floatbv[10][5] small_float; // 4 exponent bits (bias 7), 5 fraction bits

int main()
{
  small_float x, y;
  __CPROVER_assume(x >= (small_float)128.0 && x <= (small_float)128.0);
  __CPROVER_assume(y >= (small_float)-0.984375 && y <= (small_float)-0.984375);
  small_float z = x + y; // exactly 127.015625, which rounds to 128 (neighbours 126 and 128)
  __CPROVER_assert(z == (small_float)128.0, "128 + (-0.984375) = 128");
}
```

With `__CPROVER_floatbv[9][4]` (`f + 3 = 7`) and `y = -0.96875` the same program verifies in
all three configurations.

### Observations

* **O1 — `to_integer` ignores its rounding-mode operand.**
  `float_bv.cpp:402` builds `rounding_mode_bitst rounding_mode_bits(rm)` and
  never uses it ("hard-wired to round-to-zero").  This is correct for C,
  whose float-to-integer conversion always truncates
  (`adjust_float_expressions.cpp:193` passes `ROUND_TO_ZERO`), but a
  front end that passes another mode would silently get truncation.
  `float_utils.cpp` has a `PRECONDITION` for this; `float_bv.cpp` has none.
  `toInteger_spec` is stated for truncation and the operand does not
  appear in `toInteger`.
* **O2 — `round_to_integral` can produce an infinity.**  Documented in its
  header comment (`float_bv.cpp:598`): in formats whose `bias < f`
  (for instance `__CPROVER_floatbv[28][23]`) rounding up one of the largest
  finite values carries into the all-ones exponent.  This is the IEEE
  overflow-to-infinity result for the modes that round up, and
  `roundToIntegral_spec` states it (`rtiSpec`, `Spec/Integral.lean`).
  `onePacked` and `halfPacked` model `ieee_floatt::pack()` of `1` and
  `0.5` (`one_key`, `half_key` check their magnitudes).
* **O3 — `normalization_shift` needs a fraction of at least two bits.**  Its
  `INVARIANT(fraction_bits > distance)` fails for `fraction_bits = 1`
  (`address_bits(1) = 1`, `distance = 1`).  Every caller passes at least
  `f + 1 ≥ 2` bits (`rounder_spec` assumes `2 ≤ fraction.w`).  Unlike
  `float_utils.cpp`, `float_bv.cpp` has no dead zero extension.
* **O4 — what `rounder_spec` assumes.**  The exponent must fit the type
  `normalization_shift` extends it to: `-2^(ext-1) ≤ exponent - (n - 1)`
  with `ext = max(address_bits(n), exponent_bits + 1)` after the
  exponent is sign-extended to `max(address_bits(f), e) + 1` bits
  (`rounderExt`).  Every `unpack`ed operand and the `add_sub`/`mul`
  exponent arithmetic stay far inside it.  The shift distances `2^stage` of
  `sticky_right_shift` are constants; assumption C2 (`README.md`) requires
  them to be below `2^31`, that is, exponent types of at most 29 bits.

A differential check of the model against the C++ was run with
`cbmc --z3` (the SMT-LIB back end, which bit-blasts floats through
`float_bvt`): for every rounding mode, `__CPROVER_round_to_integralf(x, m)`
satisfies the integral-part, direction and tie properties for all
`|x| ≤ 2^20`, and `(int)x` truncates for all `0 ≤ x < 2^23`.

## 2. Mapping

| C++ | Model | Theorem |
|---|---|---|
| `abs`, `float_bv.cpp:212` | `abs` (`Impl/Classify`) | `abs_spec` (`Proof/Classify`) |
| `negation`, `float_bv.cpp:224` | `negation` | `negation_spec` |
| `is_equal`, `float_bv.cpp:236` | `isEqual` | `isEqual_spec` (`Proof/Relation`) |
| `is_zero`, `float_bv.cpp:260` | `isZero` | `isZero_spec` |
| `exponent_all_ones`, `float_bv.cpp:278` | `exponentAllOnes` | `exponentAllOnes_eq` |
| `exponent_all_zeros`, `float_bv.cpp:289` | `exponentAllZeros` | `exponentAllZeros_eq` |
| `fraction_all_zeros`, `float_bv.cpp:300` | `fractionAllZeros` | `fractionAllZeros_eq` |
| `rounding_mode_bitst::get`, `float_bv.cpp:312` | `RMBits.get` | `rmBits_get` |
| `sign_bit`, `float_bv.cpp:332` | `signBit` | `signBit_spec` |
| `to_integer`, `float_bv.cpp:402` | `toInteger`, `toIntegerOf` (`Impl/ToInteger`) | `toInteger_spec` (`Proof/ToInteger`) |
| `address_bits`, `arith_tools.cpp:190` | `addressBits` | `addressBits_spec` |
| `round_up`, `float_bv.cpp:555` | `roundUpB` (`Impl/RoundToIntegral`) | `roundUpB_lt1`, `roundUpB_ge1` (`Proof/RoundToIntegral`, `Proof/RtiGe1`) |
| `round_to_integral`, `float_bv.cpp:609` | `roundToIntegral`, `rtiExponent`, `rtiResult` | `roundToIntegral_spec` (`Proof/RoundToIntegral`) |
| `isnormal`, `float_bv.cpp:686` | `isnormal` | `isnormal_eq` |
| `relation`, `float_bv.cpp:1203` | `relation`, `relationBase` | `relation_spec` (`Proof/Relation`) |
| `isinf`, `float_bv.cpp:1288` | `isinf` | `isinf_spec` |
| `isfinite`, `float_bv.cpp:1299` | `isfinite` | `isfinite_spec` |
| `get_exponent`, `float_bv.cpp:1309` | `getExponent` | `getExponent_eq` |
| `get_fraction`, `float_bv.cpp:1319` | `getFraction` | `getFraction_eq` |
| `isnan`, `float_bv.cpp:1328` | `isnan` | `isnan_spec` |
| `normalization_shift`, `float_bv.cpp:1340` | `normalizationShift`, `normLoop` (`Impl/Rounder`) | `normalizationShift_spec`, `normLoop_spec` (`Proof/RounderNorm`) |
| `denormalization_shift`, `float_bv.cpp:1398` | `denormalizationShift` | `denormalizationShift_spec` (`Proof/RounderDenorm`) |
| `rounder`, `float_bv.cpp:1478` | `rounder` | `rounder_spec` (`Proof/Rounder`; G1) |
| `fraction_rounding_decision`, `float_bv.cpp:1524` | `fractionRoundingDecision` | `frd_spec` (`Proof/RounderRound`) |
| `round_fraction`, `float_bv.cpp:1590` | `roundFraction` | `roundFraction_spec` (`Proof/RounderRound`) |
| `round_exponent`, `float_bv.cpp:1700` | `roundExponent` | `finish_spec` (`Proof/RounderFinish`; G1) |
| `bias`, `float_bv.cpp:1768` | `bias` | `bias_pack_spec` (`Proof/RounderFinish`) |
| `add_bias`, `float_bv.cpp:1802` | `addBias` | `bias_pack_spec`, `expField_eq` |
| `sub_bias`, `float_bv.cpp:1814` | `subBias` (`Impl/Unpack`) | `subBias_toInt` (`Proof/Unpack`) |
| `unpack`, `float_bv.cpp:1826` | `unpack` | `unpack_spec`, `unpack_flags`, `unpack_fin` |
| `pack`, `float_bv.cpp:1861` | `pack` | `pack_spec`, `dec_concat` (`Proof/RounderFinish`) |
| `sticky_right_shift`, `float_bv.cpp:1895` | `stickyRightShift`, `stickyLoop` | `stickyLoop_spec` (`Proof/RounderDenorm`) |
| `subtract_exponents`, `float_bv.cpp:698` | `subtractExponents` (`Impl/AddSub`) | `addSub_subtractExponents` (`Proof/AddSubCircuit`) |
| `add_sub`, `float_bv.cpp:719` | `addSub`, `addSubUnpacked`, `addSubUFloat` | `addSub_spec` (`Proof/AddSub`; G1, G3), `addSubUFloat_spec`, `addSub_finite_core`, `addSub_core` (`Proof/AddSubArith`) |
| `limit_distance`, `float_bv.cpp:867` | `limitDistance` | `addSub_limit`, `addSub_distance` (`Proof/AddSubCircuit`; G3) |

## 3. The operators (`Spec/ExprSem.lean`)

Conventions the model rests on, with where they were read off:

| Operator | Meaning | Source |
|---|---|---|
| `typecast_exprt` between integer types | extend by the source sign bit if the *source* is signed (whatever the destination), else by zero; narrower destination truncates | `boolbv_typecast.cpp:374-394` |
| `typecast_exprt` from/to `bv` and `floatbv` | pattern unchanged (truncation only) | `boolbv_typecast.cpp:196-202`, `boolbv_typecast.cpp:431-437` |
| `extractbits_exprt(src, lower, type)` | bits `lower ..` of `src`, least significant first | `boolbv_extractbits.cpp:43` |
| `extractbit_exprt(src, i)` | bit `i`; **a fresh variable if `i` is out of range** | `boolbv_extractbit.cpp:31` |
| `concatenation_exprt` | first operand is most significant | `boolbv_concatenation.cpp:35-38` |
| `lt`, `ge` | signed for `signedbv`, unsigned otherwise | `boolbv_bv_rel.cpp:57-59` |
| `sign_exprt` | sign bit for `signedbv`/`floatbv`, `false` for `unsignedbv` | `boolbv.cpp:408-411` |
| `shl_exprt`, `lshr_exprt` | the distance is read unsigned; large distances: finding F1 of `../flattening/AUDIT.md` | `boolbv_shift.cpp:59-68` |
| `abs_exprt` | `bv_utilst::absolute_value` | `boolbv_abs.cpp:30` |

## 4. Not modelled

`mul`, `div`, `fma`, `conversion`, `from_signed_integer`,
`from_unsigned_integer`, `convert` (the dispatcher),
`rounding_mode_bitst` as a C++ class beyond `get`.  `float_approximation.cpp` is not modelled either.
