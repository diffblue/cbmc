/-
Module: `float_utilst::div`

Models `float_div_exponent_width` and `float_utilst::div`
(`src/solvers/floatbv/float_utils.cpp`): unpack both operands, normalise the
dividend, divide the fractions with `spec.f + 2` more bits of precision,
subtract the exponents, combine the flags, and round.  The `INVARIANT` that
`normalization_shift` keeps the width of the fraction is not modelled (it is
a consequence: `normalizationShift_length`).  `rounding_mode_bits` is a
member of `float_utilst`; the model passes it as `mb`.
-/

import Floatbv.Impl.Mul

namespace Floatbv

open Flattening

variable (P : PropIface) (sp : FSpec) (mb : ModeBits)

/-- `float_div_exponent_width(spec)`:
`std::max(spec.e, address_bits(spec.f)) + 2`. -/
def floatDivExponentWidth : Nat := max sp.e (addressBits sp.f) + 2

/-- The last part of `div`, from the `is_not_zero(rem)` on, as a function of
the unpacked operands, the normalised dividend's exponent `dex`, the quotient
`q` and the remainder `rem` of the division: see `div`. -/
def divFinish (u1 u2 : UFloat) (dex q rem : Bv) (s : P.St) : Bv × P.St :=
  let hr := isNotZero P rem s
  let fr := hr.1 :: q
  let exponent2 := signExt u2.exponent dex.length
  let added := sub P dex exponent2 hr.2
  let ex := add P added.1 (buildConstant (sp.f : Int) added.1.length) added.2
  let sg := P.lxor u1.sign u2.sign ex.2
  let a1 := P.land u1.NaN.not u2.zero sg.2
  let a2 := P.land u1.zero.not a1.1 a1.2
  let b1 := P.land u2.NaN.not u2.zero.not a2.2
  let b2 := P.land u1.infinity b1.1 b1.2
  let inf := P.lor a2.1 b2.1 b2.2
  let n1 := P.land u1.zero u2.zero inf.2
  let n2 := P.land u1.infinity u2.infinity n1.2
  let n3 := P.lor n1.1 n2.1 n2.2
  let n4 := P.lor u2.NaN n3.1 n3.2
  let nan := P.lor u1.NaN n4.1 n4.2
  let fz := P.land u1.NaN.not u2.infinity nan.2
  let fr' := select P fz.1 (zeros fr.length) fr fz.2
  roundAndPack P sp mb
    { fraction := fr'.1, exponent := ex.1, sign := sg.1, infinity := inf.1, NaN := nan.1 }
    fr'.2

/-- The middle part of `div`, from `fraction1` to the division, as a function
of the unpacked operands and the normalised dividend's fraction `dfr` and
exponent `dex`: `fraction1` is `dfr` shifted up by `n + 1` bits (`div_width =
2 n + 1` for `n` fraction bits), `fraction2` the divisor's fraction
zero-extended. -/
def divTail (u1 u2 : UFloat) (dfr dex : Bv) (s : P.St) : Bv × P.St :=
  let divWidth := dfr.length * 2 + 1
  let fraction1 := zeros (divWidth - dfr.length) ++ dfr
  let fraction2 := zeroExt u2.fraction divWidth
  let dv := unsignedDivider P fraction1 fraction2 s
  divFinish P sp mb u1 u2 dex dv.1.1 dv.1.2 dv.2

/-- The part of `div` after the two `unpack`s, as a function of the unpacked
operands `u1` (of `src1`) and `u2` (of `src2`): see `div`.  The dividend is
first normalised (`normalization_shift` extends its exponent by one bit
to `float_div_exponent_width + 1`). -/
def divBody (u1 u2 : UFloat) (s : P.St) : Bv × P.St :=
  let dex0 := signExt u1.exponent (floatDivExponentWidth sp)
  let nrm := normalizationShift P u1.fraction dex0 s
  divTail P sp mb u1 u2 nrm.1.1 nrm.1.2 nrm.2

/-- `float_utilst::div(src1, src2)`:
```cpp
  // unpack
  const unbiased_floatt unpacked1=unpack(src1);
  const unbiased_floatt unpacked2=unpack(src2);

  bvt dividend_fraction = unpacked1.fraction;
  bvt dividend_exponent =
    bv_utils.sign_extension(unpacked1.exponent, float_div_exponent_width(spec));
  normalization_shift(dividend_fraction, dividend_exponent);
  INVARIANT(
    dividend_fraction.size() == unpacked1.fraction.size(),
    "normalization_shift keeps the width of the fraction");

  std::size_t div_width = dividend_fraction.size() * 2 + 1;

  // pad fraction1 with zeros
  bvt fraction1 = dividend_fraction;
  fraction1.reserve(div_width);
  while(fraction1.size()<div_width)
    fraction1.insert(fraction1.begin(), const_literal(false));

  // zero-extend fraction2
  const bvt fraction2=
    bv_utils.zero_extension(unpacked2.fraction, div_width);

  // divide fractions
  unbiased_floatt result;
  bvt rem;
  bv_utils.unsigned_divider(fraction1, fraction2, result.fraction, rem);

  // is there a remainder?
  literalt have_remainder=bv_utils.is_not_zero(rem);

  // we throw this into the result, as one additional bit,
  // to get the right rounding decision
  result.fraction.insert(
    result.fraction.begin(), have_remainder);

  const std::size_t exponent_width = dividend_exponent.size();
  const bvt &exponent1 = dividend_exponent;
  const bvt exponent2 =
    bv_utils.sign_extension(unpacked2.exponent, exponent_width);

  // subtract exponents
  bvt added_exponent=bv_utils.sub(exponent1, exponent2);

  // adjust, as we have thown in extra fraction bits
  result.exponent=bv_utils.add(
    added_exponent,
    bv_utils.build_constant(spec.f, added_exponent.size()));

  // new sign
  result.sign=prop.lxor(unpacked1.sign, unpacked2.sign);

  // Infinity? ...
  result.infinity=
    prop.lor(
      prop.land(!unpacked1.zero,
      prop.land(!unpacked1.NaN,
                unpacked2.zero)),
      prop.land(unpacked1.infinity,
      prop.land(!unpacked2.NaN,
                !unpacked2.zero)));

  // NaN?
  result.NaN=prop.lor(unpacked1.NaN,
             prop.lor(unpacked2.NaN,
             prop.lor(prop.land(unpacked1.zero, unpacked2.zero),
                      prop.land(unpacked1.infinity, unpacked2.infinity))));

  // Division by infinity produces zero, unless we have NaN
  literalt force_zero=
    prop.land(!unpacked1.NaN, unpacked2.infinity);

  result.fraction=bv_utils.select(force_zero,
    bv_utils.zeros(result.fraction.size()), result.fraction);

  return round_and_pack(result);
```
The model splits after the two `unpack`s (`divBody`), evaluates the nested
gate arguments left to right (innermost call first), and leaves out the
`INVARIANT`.  `result.zero` keeps its default, `const_literal(false)`. -/
def div (src1 src2 : Bv) (s : P.St) : Bv × P.St :=
  let u1 := unpack P sp src1 s
  let u2 := unpack P sp src2 u1.2
  divBody P sp mb u1.1 u2.1 u2.2

end Floatbv
