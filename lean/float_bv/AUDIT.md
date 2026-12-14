# Audit: `src/solvers/floatbv/float_bv.cpp` ↔ `lean/float_bv`

Line numbers are this file's own last commit; `check-citations.sh` prints
each citation with the line it points at.  Technique (A) of
[`LEAN-FOR-EBMC.md`](https://github.com/diffblue/hw-cbmc/blob/main/doc/LEAN-FOR-EBMC.md).

## 1. Findings

None so far.  The proofs of this directory found no defect in the
functions listed in section 2.  Observations:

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
* The rounder of `float_bv.cpp` has the same omission of `round_to_away`
  in `overflow_to_inf` as `float_utils.cpp` (finding G1 of
  `../floatbv/AUDIT.md`, now at `float_bv.cpp:1714`); it is outside the
  functions modelled here.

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
| `relation`, `float_bv.cpp:1197` | `relation`, `relationBase` | `relation_spec` (`Proof/Relation`) |
| `isinf`, `float_bv.cpp:1282` | `isinf` | `isinf_spec` |
| `isfinite`, `float_bv.cpp:1293` | `isfinite` | `isfinite_spec` |
| `get_exponent`, `float_bv.cpp:1303` | `getExponent` | `getExponent_eq` |
| `get_fraction`, `float_bv.cpp:1313` | `getFraction` | `getFraction_eq` |
| `isnan`, `float_bv.cpp:1322` | `isnan` | `isnan_spec` |
| `sub_bias`, `float_bv.cpp:1788` | `subBias` (`Impl/Unpack`) | `subBias_toInt` (`Proof/Unpack`) |
| `unpack`, `float_bv.cpp:1800` | `unpack` | `unpack_spec`, `unpack_flags`, `unpack_fin` |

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

`add_sub`, `mul`, `div`, `fma`, `conversion`, `from_signed_integer`,
`from_unsigned_integer`, `rounder` and its helpers, `bias`, `pack`,
`convert` (the dispatcher), `rounding_mode_bitst` as a C++ class beyond
`get`.  `float_approximation.cpp` is not modelled either.
