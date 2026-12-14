/-
Module: `to_integer`

Models `float_utilst::to_integer` (`src/solvers/floatbv/float_utils.cpp`),
using `addressBits` (`Impl/Rounder`).
-/

import Floatbv.Impl.Unpack
import Floatbv.Impl.Rounder

namespace Floatbv

open Flattening

variable (P : PropIface) (sp : FSpec)

/-- The part of `to_integer` from the shift on: `fraction` is the
unpacked fraction, with the zeros of `lsb_extension` below it if needed. -/
def toIntegerShift (u : UFloat) (fraction : Bv) (destWidth : Nat) (isSigned : Bool)
    (s : P.St) : Bv × P.St :=
  let dw := max u.exponent.length (addressBits fraction.length + 1)
  let offset := buildConstant ((fraction.length - 1 : Nat) : Int) dw
  let dist := sub P offset (signExt u.exponent dw) s
  let sh := shiftBv P fraction .lright dist.1 dist.2
  let res := landAll P (signBit u.exponent).not sh.1 sh.2
  let chopped := res.1.take destWidth
  if isSigned then condNegate P chopped u.sign res.2 else (chopped, res.2)

/-- The part of `to_integer` after `unpack`, for the unpacked float `u`. -/
def toIntegerFrom (u : UFloat) (destWidth : Nat) (isSigned : Bool) (s : P.St) : Bv × P.St :=
  let fraction := if destWidth > u.fraction.length then
      zeros (destWidth - u.fraction.length) ++ u.fraction else u.fraction
  toIntegerShift P u fraction destWidth isSigned s

/-- `to_integer(src, dest_width, is_signed)`:
```cpp
  PRECONDITION(src.size() == spec.width());
  // The following is the usual case in ANSI-C, and we optimize for that.
  PRECONDITION(rounding_mode_bits.round_to_zero.is_true());

  // Keep in sync with float_bvt::to_integer — the body below is a
  // line-for-line translation of that function between the
  // literalt/bvt and exprt APIs.

  const unbiased_floatt unpacked = unpack(src);

  bvt fraction = unpacked.fraction;

  if(dest_width > fraction.size())
  {
    bvt lsb_extension =
      bv_utils.build_constant(0U, dest_width - fraction.size());
    fraction.insert(
      fraction.begin(), lsb_extension.begin(), lsb_extension.end());
  }

  const std::size_t distance_width =
    std::max(unpacked.exponent.size(), address_bits(fraction.size()) + 1);
  bvt offset = bv_utils.build_constant(fraction.size() - 1, distance_width);
  bvt distance = bv_utils.sub(
    offset, bv_utils.sign_extension(unpacked.exponent, distance_width));
  bvt shift_result =
    bv_utils.shift(fraction, bv_utilst::shiftt::SHIFT_LRIGHT, distance);

  // if the exponent is negative, we have zero anyways
  bvt result = shift_result;
  literalt exponent_sign = unpacked.exponent[unpacked.exponent.size() - 1];

  for(std::size_t i = 0; i < result.size(); i++)
    result[i] = prop.land(result[i], !exponent_sign);

  // chop out the right number of bits from the result
  if(result.size() > dest_width)
  {
    result.resize(dest_width);
  }

  // if signed, apply sign.
  if(is_signed)
    result = bv_utils.cond_negate(result, unpacked.sign);
  else
  {
    // It's unclear what the behaviour for negative floats
    // to integer shall be.
  }

  return result;
```
`fraction.insert(begin, ...)` puts the zeros at the low end.  The
precondition `round_to_zero.is_true()` is not part of the model: the
function does not look at the rounding mode. -/
def toInteger (src : Bv) (destWidth : Nat) (isSigned : Bool) (s : P.St) : Bv × P.St :=
  let un := unpack P sp src s
  toIntegerFrom P un.1 destWidth isSigned un.2

end Floatbv
