/-
Module: `mul` of `float_bvt`

Models `float_bvt::mul` of `src/solvers/floatbv/float_bv.cpp`: unpack both
operands, multiply the fractions at double width, add the exponents (two
bits wider), combine the flags, and round.  The operators are those of
`Spec/ExprSem.lean`; the rounding mode operand is only used through the
five comparisons of `rounding_mode_bitst` (`RMBits`), as in `rounder`.
-/

import FloatBv.Impl.Rounder

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

/-- The unbiased float `float_bvt::mul` hands to `rounder`:
```cpp
  // zero-extend the fractions (unpacked fraction has the hidden bit)
  typet new_fraction_type=unsignedbv_typet((spec.f+1)*2);
  const exprt fraction1 =
    zero_extend_exprt{unpacked1.fraction, new_fraction_type};
  const exprt fraction2 =
    zero_extend_exprt{unpacked2.fraction, new_fraction_type};

  // multiply the fractions
  unbiased_floatt result;
  result.fraction=mult_exprt(fraction1, fraction2);

  // extend exponents to account for overflow
  // add two bits, as we do extra arithmetic on it later
  typet new_exponent_type=signedbv_typet(spec.e+2);
  const exprt exponent1=typecast_exprt(unpacked1.exponent, new_exponent_type);
  const exprt exponent2=typecast_exprt(unpacked2.exponent, new_exponent_type);

  const plus_exprt added_exponent(exponent1, exponent2);

  // Adjust exponent; we are thowing in an extra fraction bit,
  // it has been extended above.
  result.exponent=
    plus_exprt(added_exponent, from_integer(1, new_exponent_type));

  // new sign
  result.sign=notequal_exprt(unpacked1.sign, unpacked2.sign);

  // infinity?
  result.infinity=or_exprt(unpacked1.infinity, unpacked2.infinity);

  // NaN?
  result.NaN = disjunction(
    {isnan(src1, spec),
     isnan(src2, spec),
     // infinity * 0 is NaN!
     and_exprt(unpacked1.zero, unpacked2.infinity),
     and_exprt(unpacked2.zero, unpacked1.infinity)});
```
`zero_extend_exprt` of an unsigned operand is `typecast_exprt` to the wider
unsigned type, `BV.resize false`.  `result.zero` is never set and never
read by `rounder`; it is `false` here. -/
def mulUnpacked (src1 src2 : BV) : UFloat :=
  let u1 := unpack sp src1
  let u2 := unpack sp src2
  { sign := u1.sign != u2.sign
    infinity := u1.infinity || u2.infinity
    zero := false
    NaN := isnan sp src1 || isnan sp src2 || (u1.zero && u2.infinity) ||
      (u2.zero && u1.infinity)
    fraction := (u1.fraction.resize false ((sp.f + 1) * 2)).mul
      (u2.fraction.resize false ((sp.f + 1) * 2))
    exponent := ((u1.exponent.resize true (sp.e + 2)).add
      (u2.exponent.resize true (sp.e + 2))).add (BV.ofInt (sp.e + 2) 1) }

/-- `float_bvt::mul(src1, src2, rm, spec)`: `return rounder(result, rm, spec);`
-/
def mul (b : RMBits) (src1 src2 : BV) : BV :=
  rounder sp b (mulUnpacked sp src1 src2)

end FloatBv
