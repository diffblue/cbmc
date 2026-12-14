/-
Module: `unpack` of `float_bvt`

Models `float_bvt::unbiased_floatt` (`float_bv.h`), `float_bvt::unpack` and
`float_bvt::sub_bias` (`src/solvers/floatbv/float_bv.cpp`), the
`exprt`-level counterpart of `float_utilst::unpack`
(`../floatbv/Floatbv/Impl/Unpack.lean`).  The members of the C++ struct are
expressions; here they are their values, a `Bool` for each flag and a `BV`
for the fraction (with the hidden bit on top) and the signed exponent.
-/

import FloatBv.Impl.Classify

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

/-- `float_bvt::unbiased_floatt`, as values. -/
structure UFloat where
  sign : Bool
  infinity : Bool
  zero : Bool
  NaN : Bool
  fraction : BV
  exponent : BV

/-- `float_bvt::sub_bias`:
```cpp
  typet t=signedbv_typet(spec.e);
  return minus_exprt(typecast_exprt(src, t), from_integer(spec.bias(), t));
```
-/
def subBias (src : BV) : BV := (src.resize false sp.e).sub (BV.ofNat sp.e sp.bias)

/-- `float_bvt::unpack`:
```cpp
  result.sign=sign_bit(src);
  result.fraction=get_fraction(src, spec);
  exprt hidden_bit=isnormal(src, spec);
  result.fraction=
    concatenation_exprt(hidden_bit, result.fraction, unsignedbv_typet(spec.f+1));
  result.exponent=get_exponent(src, spec);
  exprt denormal=exponent_all_zeros(src, spec);
  result.exponent=
    if_exprt(denormal,
      from_integer(-spec.bias()+1, signedbv_typet(spec.e)),
      sub_bias(result.exponent, spec));
  result.infinity=isinf(src, spec);
  result.zero = is_zero(src);
  result.NaN=isnan(src, spec);
```
-/
def unpack (src : BV) : UFloat where
  sign := signBit src
  fraction := BV.concat (BV.ofBool (isnormal sp src)) (getFraction sp src)
  exponent :=
    if exponentAllZeros sp src then BV.ofInt sp.e (1 - (sp.bias : Int))
    else subBias sp (getExponent sp src)
  infinity := isinf sp src
  zero := isZero src
  NaN := isnan sp src

end FloatBv
