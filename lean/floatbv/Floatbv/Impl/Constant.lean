/-
Module: `float_utilst::build_constant`

Models `build_constant` (`src/solvers/floatbv/float_utils.cpp`):

```cpp
bvt float_utilst::build_constant(const ieee_float_valuet &src)
{
  unbiased_floatt result;

  result.sign=const_literal(src.get_sign());
  result.NaN=const_literal(src.is_NaN());
  result.infinity=const_literal(src.is_infinity());
  result.exponent=bv_utils.build_constant(src.get_exponent(), spec.e);
  result.fraction=bv_utils.build_constant(src.get_fraction(), spec.f+1);

  return pack(bias(result));
}
```

An `ieee_float_valuet` (`src/util/ieee_float.h`) is passed as its fields:
the sign, the two flags, the unbiased exponent `E` and the fraction `F`
with explicit hidden bit (the value is `F * 2^(E - f)`).
-/

import Floatbv.Impl.Unpack

namespace Floatbv

open Flattening

variable (P : PropIface) (sp : FSpec)

/-- The `unbiased_floatt` `build_constant` fills in. -/
def constU (sign isNaN isInf : Bool) (E : Int) (F : Nat) : UFloat :=
  { sign := Lit.const sign, NaN := Lit.const isNaN, infinity := Lit.const isInf,
    exponent := buildConstant E sp.e, fraction := buildConstant F (sp.f + 1) }

/-- `build_constant(src)` for `src` with the given fields. -/
def fBuildConstant (sign isNaN isInf : Bool) (E : Int) (F : Nat) (s : P.St) : Bv × P.St :=
  let b := bias P sp (constU sp sign isNaN isInf E F) s
  pack P sp b.1 b.2

end Floatbv
