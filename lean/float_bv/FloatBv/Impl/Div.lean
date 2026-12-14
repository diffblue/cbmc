/-
Module: `div` of `float_bvt`

Models `float_div_exponent_width` (`float_utils.cpp`) and `float_bvt::div`
of `src/solvers/floatbv/float_bv.cpp`: unpack both operands, normalize the
dividend, divide the padded fractions with a remainder, put "the remainder
is not zero" below the quotient as a sticky bit, subtract the exponents,
combine the flags, and round.

`div_exprt` and `mod_exprt` of unsigned operands are `bv_utilst::divider`
(`unsigned_divider`, `lean/flattening`): the quotient and remainder of the
operands when the divisor is not zero, and **unconstrained values** of the
result width when it is (`DivRel` in `lean/flattening/Flattening/Proof/
Divider.lean`).  `div` below takes these values as arguments `zq` and `zr`,
so every theorem about `div` holds for all of them.
-/

import FloatBv.Impl.Mul

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

namespace BV

/-- `div_exprt` of unsigned operands: the quotient, or, for a zero divisor, an
arbitrary value `z` of the result width. -/
def udiv (z : Nat) (a b : BV) : BV :=
  if b.v = 0 then ⟨a.w, z % 2 ^ a.w⟩ else ⟨a.w, a.v / b.v⟩

/-- `mod_exprt` of unsigned operands: the remainder, or, for a zero divisor, an
arbitrary value `z` of the result width. -/
def umod (z : Nat) (a b : BV) : BV :=
  if b.v = 0 then ⟨a.w, z % 2 ^ a.w⟩ else ⟨a.w, a.v % b.v⟩

end BV

/-- `float_div_exponent_width`:
```cpp
  return std::max(spec.e, address_bits(spec.f)) + 2;
```
-/
def floatDivExponentWidth : Nat := max sp.e (addressBits sp.f) + 2

/-- The unbiased float `float_bvt::div` hands to `rounder`:
```cpp
  exprt dividend_fraction = unpacked1.fraction;
  exprt dividend_exponent = typecast_exprt{
    unpacked1.exponent, signedbv_typet{float_div_exponent_width(spec)}};
  normalization_shift(dividend_fraction, dividend_exponent);
  const std::size_t fraction_width =
    to_unsignedbv_type(dividend_fraction.type()).get_width();

  std::size_t div_width = fraction_width * 2 + 1;

  // pad fraction1 with zeros
  const concatenation_exprt fraction1(
    dividend_fraction,
    from_integer(0, unsignedbv_typet(div_width - fraction_width)),
    unsignedbv_typet(div_width));

  // zero-extend fraction2 to match fraction1
  const zero_extend_exprt fraction2{unpacked2.fraction, fraction1.type()};

  // divide fractions
  unbiased_floatt result;
  exprt rem;

  result.fraction=div_exprt(fraction1, fraction2);
  rem=mod_exprt(fraction1, fraction2);

  // is there a remainder?
  const notequal_exprt have_remainder(rem, from_integer(0, rem.type()));

  // we throw this into the result, as least-significant bit,
  // to get the right rounding decision
  result.fraction=
    concatenation_exprt(
      result.fraction, have_remainder, unsignedbv_typet(div_width+1));

  const signedbv_typet &exponent_type =
    to_signedbv_type(dividend_exponent.type());
  const exprt &exponent1 = dividend_exponent;
  const typecast_exprt exponent2{unpacked2.exponent, exponent_type};

  // subtract exponents
  const minus_exprt added_exponent(exponent1, exponent2);

  // adjust, as we have thown in extra fraction bits
  result.exponent=plus_exprt(
    added_exponent,
    from_integer(spec.f, added_exponent.type()));

  // new sign
  result.sign=notequal_exprt(unpacked1.sign, unpacked2.sign);

  result.infinity=
    or_exprt(
      and_exprt(not_exprt(unpacked1.zero),
      and_exprt(not_exprt(unpacked1.NaN),
                unpacked2.zero)),
      and_exprt(unpacked1.infinity,
      and_exprt(not_exprt(unpacked2.NaN),
                not_exprt(unpacked2.zero))));

  result.NaN=or_exprt(unpacked1.NaN,
             or_exprt(unpacked2.NaN,
             or_exprt(and_exprt(unpacked1.zero, unpacked2.zero),
                      and_exprt(unpacked1.infinity, unpacked2.infinity))));

  // Division by infinity produces zero, unless we have NaN
  const and_exprt force_zero(not_exprt(unpacked1.NaN), unpacked2.infinity);

  result.fraction=
    if_exprt(
      force_zero,
      from_integer(0, result.fraction.type()),
      result.fraction);
```
`normalization_shift` returns the shifted fraction and the extended, reduced
exponent (`normalizationShift`).  `zq` and `zr` are the values of the
quotient and of the remainder when the divisor fraction is zero (see the
header).  `result.zero` is never set and never read by `rounder`. -/
def divUnpacked (zq zr : Nat) (src1 src2 : BV) : UFloat :=
  let u1 := unpack sp src1
  let u2 := unpack sp src2
  let n := normalizationShift u1.fraction
    (u1.exponent.resize true (floatDivExponentWidth sp))
  let fractionWidth := n.1.w
  let divWidth := fractionWidth * 2 + 1
  let fraction1 := BV.concat n.1 ⟨divWidth - fractionWidth, 0⟩
  let fraction2 := u2.fraction.resize false fraction1.w
  let quotient := BV.udiv zq fraction1 fraction2
  let rem := BV.umod zr fraction1 fraction2
  let haveRemainder := decide (rem.v ≠ 0)
  let fraction := BV.concat quotient (BV.ofBool haveRemainder)
  let forceZero := !u1.NaN && u2.infinity
  { sign := u1.sign != u2.sign
    infinity := (!u1.zero && (!u1.NaN && u2.zero)) ||
      (u1.infinity && (!u2.NaN && !u2.zero))
    zero := false
    NaN := u1.NaN || (u2.NaN || ((u1.zero && u2.zero) || (u1.infinity && u2.infinity)))
    fraction := if forceZero then ⟨fraction.w, 0⟩ else fraction
    exponent := ((n.2).sub (u2.exponent.resize true n.2.w)).add (BV.ofInt n.2.w sp.f) }

/-- `float_bvt::div(src1, src2, rm, spec)`: `return rounder(result, rm, spec);` -/
def div (b : RMBits) (zq zr : Nat) (src1 src2 : BV) : BV :=
  rounder sp b (divUnpacked sp zq zr src1 src2)

end FloatBv
