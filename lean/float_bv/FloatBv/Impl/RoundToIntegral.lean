/-
Module: `round_up` and `round_to_integral` of `float_bvt`

Models `float_bvt::round_up` and `float_bvt::round_to_integral`
(`src/solvers/floatbv/float_bv.cpp`), which rounds a floating-point operand
to an integral value, computed on the packed representation.  As in the C++,
the rounding-mode operand is an expression compared with the five mode
constants (`RMBits.get`, `Impl/Classify.lean`).

`one_packed` and `half_packed` are `ieee_floatt::pack()` of `1` and `0.5`
(`ieee_floatt::from_integer(1)`, `build(1, -1)`).  In a format with
`bias ≥ 2` these are the patterns with biased exponent `bias` and `bias - 1`
and zero fraction; with `bias = 1` (two exponent bits) `0.5` is the
subnormal with the top fraction bit set.  `decode_onePacked` and
`decode_halfPacked` (`Proof/RoundToIntegral.lean`) check that they denote
`1` and `0.5`.
-/

import FloatBv.Impl.ToInteger

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

/-- `float_bvt::round_up`:
```cpp
  return if_exprt{rounding_mode_bits.round_to_even, and_exprt{rbit, or_exprt{lsb, sticky}},
    if_exprt{rounding_mode_bits.round_to_away, rbit,
      if_exprt{rounding_mode_bits.round_to_plus_inf,
        and_exprt{not_exprt{sign}, or_exprt{rbit, sticky}},
        if_exprt{rounding_mode_bits.round_to_minus_inf,
          and_exprt{sign, or_exprt{rbit, sticky}}, false_exprt{}}}}};
```
-/
def roundUpB (b : RMBits) (sign lsb rbit sticky : Bool) : Bool :=
  if b.even then rbit && (lsb || sticky)
  else if b.away then rbit
  else if b.plusInf then !sign && (rbit || sticky)
  else if b.minusInf then sign && (rbit || sticky)
  else false

/-- `pack()` of `1`. -/
def onePacked : Nat := sp.bias * 2 ^ sp.f

/-- `pack()` of `0.5`. -/
def halfPacked : Nat := if 2 ≤ sp.bias then (sp.bias - 1) * 2 ^ sp.f else 2 ^ (sp.f - 1)

/-- `float_bvt::round_to_integral`:
```cpp
  const unsignedbv_typet uint_type{width};
  const exprt src_uint = extractbits_exprt{src, 0, uint_type};
  const exprt sign = sign_bit(src);
  const exprt is_special = or_exprt{isnan(src, spec), isinf(src, spec), is_zero(src)};
  const signedbv_typet exp_type{std::max(spec.e, address_bits(spec.f)) + 2};
  const exprt biased_exp = get_exponent(src, spec);
  const exprt exponent = minus_exprt{
    if_exprt{equal_exprt{biased_exp, from_integer(0, biased_exp.type())},
      from_integer(1, exp_type), typecast_exprt{biased_exp, exp_type}},
    from_integer(spec.bias(), exp_type)};
  const exprt exp_ge_f = binary_relation_exprt{exponent, ID_ge, from_integer(spec.f, exp_type)};
  const exprt magnitude = bitand_exprt{src_uint, from_integer(magnitude_mask, uint_type)};
  const exprt abs_lt_1 = binary_relation_exprt{magnitude, ID_lt, one_packed};
  const exprt drop = typecast_exprt{minus_exprt{from_integer(spec.f, exp_type), exponent}, uint_type};
  const exprt unit_ge1 = shl_exprt{one_uint, drop};
  const exprt low_mask_ge1 = minus_exprt{unit_ge1, one_uint};
  const exprt lsb_ge1 = notequal_exprt{bitand_exprt{src_uint, unit_ge1}, zero_uint};
  const exprt rbit_ge1 = notequal_exprt{bitand_exprt{src_uint, lshr_exprt{unit_ge1, one_uint}}, zero_uint};
  const exprt sticky_ge1 = notequal_exprt{bitand_exprt{src_uint, lshr_exprt{low_mask_ge1, one_uint}}, zero_uint};
  const exprt rbit_lt1 = binary_relation_exprt{magnitude, ID_ge, half_packed};
  const exprt sticky_lt1 = notequal_exprt{magnitude, half_packed};
  const exprt low_mask = if_exprt{abs_lt_1, from_integer(magnitude_mask, uint_type), low_mask_ge1};
  const exprt unit = if_exprt{abs_lt_1, one_packed, unit_ge1};
  const exprt inc = round_up(rounding_mode_bitst{rm}, sign,
    and_exprt{not_exprt{abs_lt_1}, lsb_ge1},
    if_exprt{abs_lt_1, rbit_lt1, rbit_ge1}, if_exprt{abs_lt_1, sticky_lt1, sticky_ge1});
  const exprt masked = bitand_exprt{src_uint, bitnot_exprt{low_mask}};
  const exprt result_uint = if_exprt{inc, plus_exprt{masked, unit}, masked};
  const exprt result = extractbits_exprt{result_uint, 0, spec.to_type()};
  return if_exprt{or_exprt{is_special, exp_ge_f}, src, result};
```
The `exponent` of the C++ is `rtiExponent`; the `result` is `rtiResult`; the
last line is `roundToIntegral`.
-/
def rtiExponent (src : BV) : BV :=
  let xw := max sp.e (addressBits sp.f) + 2
  let biasedExp := getExponent sp src
  (if decide (biasedExp = BV.ofNat sp.e 0) then BV.ofNat xw 1
   else biasedExp.resize false xw).sub (BV.ofNat xw sp.bias)

/-- The value computed for a finite non-zero operand that is not already
integral (the `result` of the C++), given the unbiased exponent. -/
def rtiResult (src rm : BV) : BV :=
  let width := sp.width
  let srcU := src.extractbits 0 width
  let zeroU := BV.ofNat width 0
  let oneU := BV.ofNat width 1
  let sign := signBit src
  let xw := max sp.e (addressBits sp.f) + 2
  let exponent := rtiExponent sp src
  let magMaskU := BV.ofNat width (2 ^ (width - 1) - 1)
  let magnitude := srcU.band magMaskU
  let oneP := BV.ofNat width (onePacked sp)
  let halfP := BV.ofNat width (halfPacked sp)
  let absLt1 := magnitude.ult oneP
  let drop := ((BV.ofNat xw sp.f).sub exponent).resize true width
  let unitGe1 := oneU.shl drop.v
  let lowMaskGe1 := unitGe1.sub oneU
  let lsbGe1 := decide (srcU.band unitGe1 ≠ zeroU)
  let rbitGe1 := decide (srcU.band (unitGe1.lshr 1) ≠ zeroU)
  let stickyGe1 := decide (srcU.band (lowMaskGe1.lshr 1) ≠ zeroU)
  let rbitLt1 := magnitude.uge halfP
  let stickyLt1 := decide (magnitude ≠ halfP)
  let lowMask := if absLt1 then magMaskU else lowMaskGe1
  let unit := if absLt1 then oneP else unitGe1
  let inc := roundUpB (RMBits.get rm) sign (!absLt1 && lsbGe1)
    (if absLt1 then rbitLt1 else rbitGe1) (if absLt1 then stickyLt1 else stickyGe1)
  let masked := srcU.band lowMask.bnot
  let resultUint := if inc then masked.add unit else masked
  resultUint.extractbits 0 width

/-- The final selection of `round_to_integral`; see `rtiExponent` and
`rtiResult` for the rest. -/
def roundToIntegral (src rm : BV) : BV :=
  let isSpecial := isnan sp src || isinf sp src || isZero src
  let xw := max sp.e (addressBits sp.f) + 2
  let expGeF := (rtiExponent sp src).sge (BV.ofNat xw sp.f)
  if isSpecial || expGeF then src else rtiResult sp src rm

end FloatBv
