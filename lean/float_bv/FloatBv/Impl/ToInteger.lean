/-
Module: `to_integer` of `float_bvt`

Models `float_bvt::to_integer`, `to_signed_integer`, `to_unsigned_integer`
(`src/solvers/floatbv/float_bv.cpp`) and `address_bits`
(`src/util/arith_tools.cpp`).  The rounding-mode operand is not used by the
C++ ("hard-wired to round-to-zero"), and so does not appear here.
-/

import FloatBv.Impl.Unpack

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

/-- The loop of `address_bits`, with the number of iterations bounded by
`fuel` (the loop doubles `x` each time, so `size` iterations suffice).
```cpp
  std::size_t result = 1;
  for(mp_integer x = 2; x < size; ++result, x *= 2) {}
```
-/
def addressBitsLoop (size : Nat) : Nat → Nat → Nat → Nat
  | 0, r, _ => r
  | fuel + 1, r, x => if x < size then addressBitsLoop size fuel (r + 1) (2 * x) else r

/-- `address_bits(size)`: the least `r ≥ 1` with `2^r ≥ size`. -/
def addressBits (size : Nat) : Nat := addressBitsLoop size size 1 2

/-- `float_bvt::to_integer` up to the sign (`toIntegerOf` applies it):
```cpp
  const unbiased_floatt unpacked=unpack(src, spec);
  const std::size_t fraction_width =
    to_unsignedbv_type(unpacked.fraction.type()).get_width();
  exprt fraction = unpacked.fraction;
  std::size_t effective_width = fraction_width;
  if(dest_width > fraction_width)
  {
    effective_width = dest_width;
    fraction = concatenation_exprt(fraction,
      from_integer(0, unsignedbv_typet(dest_width - fraction_width)),
      unsignedbv_typet(effective_width));
  }
  const signedbv_typet distance_type(std::max(
    static_cast<std::size_t>(spec.e), address_bits(effective_width) + 1));
  const exprt offset = from_integer(effective_width - 1, distance_type);
  const minus_exprt distance(
    offset, typecast_exprt(unpacked.exponent, distance_type));
  const lshr_exprt shift_result(fraction, distance);
  exprt result=shift_result;
  const sign_exprt exponent_sign(unpacked.exponent);
  result= if_exprt(exponent_sign, from_integer(0, result.type()), result);
  result=typecast_exprt(result, result_type);   // (un)signedbv(dest_width)
  if(is_signed)
    result= if_exprt(unpacked.sign, unary_minus_exprt(result), result);
```
The shift distance is the unsigned number its pattern spells
(`Spec/ExprSem.lean`). -/
def toIntegerMag (unpacked : UFloat) (destWidth : Nat) : BV :=
  let fractionWidth := unpacked.fraction.w
  let fraction :=
    if destWidth > fractionWidth then
      BV.concat unpacked.fraction ⟨destWidth - fractionWidth, 0⟩
    else unpacked.fraction
  let effectiveWidth := fraction.w
  let distW := max sp.e (addressBits effectiveWidth + 1)
  let offset := BV.ofNat distW (effectiveWidth - 1)
  let distance := offset.sub (unpacked.exponent.resize true distW)
  let shiftResult := fraction.lshr distance.v
  let result := if unpacked.exponent.sign then BV.ofNat effectiveWidth 0 else shiftResult
  result.resize false destWidth

/-- The last step of `float_bvt::to_integer`: if signed, apply the sign. -/
def toIntegerOf (unpacked : UFloat) (destWidth : Nat) (isSigned : Bool) : BV :=
  let result := toIntegerMag sp unpacked destWidth
  if isSigned then (if unpacked.sign then result.neg else result) else result

/-- `float_bvt::to_integer` of `src`: `toIntegerOf` the unpacked operand. -/
def toInteger (src : BV) (destWidth : Nat) (isSigned : Bool) : BV :=
  toIntegerOf sp (unpack sp src) destWidth isSigned

end FloatBv
