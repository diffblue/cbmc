/-
Module: `float_utilst::mul`

Models `float_utilst::mul` (`src/solvers/floatbv/float_utils.cpp`): unpack
both operands, multiply the zero-extended fractions, add the exponents,
combine the flags, and round.  `rounding_mode_bits` is a member of
`float_utilst`; the model passes it as `mb`.
-/

import Floatbv.Impl.Rounder

namespace Floatbv

open Flattening

variable (P : PropIface) (sp : FSpec) (mb : ModeBits)

/-- The part of `mul` after the two `unpack`s, as a function of the unpacked
operands `u1` (of `src1`) and `u2` (of `src2`): see `mul`. -/
def mulBody (src1 src2 : Bv) (u1 u2 : UFloat) (s : P.St) : Bv × P.St :=
  let fraction1 := zeroExt u1.fraction (u1.fraction.length * 2)
  let fraction2 := zeroExt u2.fraction (u2.fraction.length * 2)
  let fr := unsignedMultiplier P fraction1 fraction2 s
  let exponent1 := signExt u1.exponent (u1.exponent.length + 2)
  let exponent2 := signExt u2.exponent (u2.exponent.length + 2)
  let added := add P exponent1 exponent2 fr.2
  let ex := inc P added.1 added.2
  let sg := P.lxor u1.sign u2.sign ex.2
  let inf := P.lor u1.infinity u2.infinity sg.2
  let n1 := fIsNaN P sp src1 inf.2
  let n2 := fIsNaN P sp src2 n1.2
  let c3 := P.land u1.zero u2.infinity n2.2
  let c4 := P.land u2.zero u1.infinity c3.2
  let nan := P.lorL [n1.1, n2.1, c3.1, c4.1] c4.2
  roundAndPack P sp mb
    { fraction := fr.1, exponent := ex.1, sign := sg.1, infinity := inf.1, NaN := nan.1 }
    nan.2

/-- `float_utilst::mul(src1, src2)`:
```cpp
  // unpack
  const unbiased_floatt unpacked1=unpack(src1);
  const unbiased_floatt unpacked2=unpack(src2);

  // zero-extend the fractions
  const bvt fraction1=
    bv_utils.zero_extension(unpacked1.fraction, unpacked1.fraction.size()*2);
  const bvt fraction2=
    bv_utils.zero_extension(unpacked2.fraction, unpacked2.fraction.size()*2);

  // multiply fractions
  unbiased_floatt result;
  result.fraction=bv_utils.unsigned_multiplier(fraction1, fraction2);

  // extend exponents to account for overflow
  // add two bits, as we do extra arithmetic on it later
  const bvt exponent1=
    bv_utils.sign_extension(unpacked1.exponent, unpacked1.exponent.size()+2);
  const bvt exponent2=
    bv_utils.sign_extension(unpacked2.exponent, unpacked2.exponent.size()+2);

  bvt added_exponent=bv_utils.add(exponent1, exponent2);

  // adjust, we are thowing in an extra fraction bit
  // it has been extended above
  result.exponent=bv_utils.inc(added_exponent);

  // new sign
  result.sign=prop.lxor(unpacked1.sign, unpacked2.sign);

  // infinity?
  result.infinity=prop.lor(unpacked1.infinity, unpacked2.infinity);

  // NaN?
  {
    bvt NaN_cond;

    NaN_cond.push_back(is_NaN(src1));
    NaN_cond.push_back(is_NaN(src2));

    // infinity * 0 is NaN!
    NaN_cond.push_back(prop.land(unpacked1.zero, unpacked2.infinity));
    NaN_cond.push_back(prop.land(unpacked2.zero, unpacked1.infinity));

    result.NaN=prop.lor(NaN_cond);
  }

  return round_and_pack(result);
```
`result.zero` keeps its default, `const_literal(false)`.
The model is split after the two `unpack`s: see `mulBody`. -/
def mul (src1 src2 : Bv) (s : P.St) : Bv × P.St :=
  let u1 := unpack P sp src1 s
  let u2 := unpack P sp src2 u1.2
  mulBody P sp mb src1 src2 u1.1 u2.1 u2.2

end Floatbv
