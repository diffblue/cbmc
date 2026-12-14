/-
Module: `add_sub`, with `subtract_exponents` and `limit_distance`

Models `float_utilst::add_sub`, `subtract_exponents` and `limit_distance`
(`src/solvers/floatbv/float_utils.cpp`).  `add` and `sub` are
`add_sub(src1, src2, false)` and `add_sub(src1, src2, true)` in
`float_utils.h`; the model has the single function `addSub`.

The model splits `add_sub` into stages (`addSubAlign`, `addSubShiftStage`,
`addSubFlags`) that run in the order of the C++; `addSub` composes them.
Where C++ leaves the order of nested call arguments unspecified, the model
evaluates left to right; no theorem depends on it.
-/

import Floatbv.Impl.Rounder

namespace Floatbv

open Flattening

variable (P : PropIface) (sp : FSpec) (mb : ModeBits)

/-- `subtract_exponents(src1, src2)`:
```cpp
  bvt extended_exponent1=
    bv_utils.sign_extension(src1.exponent, src1.exponent.size()+1);
  bvt extended_exponent2=
    bv_utils.sign_extension(src2.exponent, src2.exponent.size()+1);
  PRECONDITION(extended_exponent1.size() == extended_exponent2.size());
  return bv_utils.sub(extended_exponent1, extended_exponent2);
```
-/
def subtractExponents (u1 u2 : UFloat) (s : P.St) : Bv × P.St :=
  sub P (signExt u1.exponent (u1.exponent.length + 1))
    (signExt u2.exponent (u2.exponent.length + 1)) s

/-- `limit_distance(dist, limit)`:
```cpp
  std::size_t nb_bits = address_bits(limit);
  bvt upper_bits=dist;
  upper_bits.erase(upper_bits.begin(), upper_bits.begin()+nb_bits);
  literalt or_upper_bits=prop.lor(upper_bits);
  bvt lower_bits=dist;
  lower_bits.resize(nb_bits);
  bvt result;
  result.resize(lower_bits.size());
  // bitwise or with or_upper_bits
  for(std::size_t i=0; i<result.size(); i++)
    result[i]=prop.lor(lower_bits[i], or_upper_bits);
  return result;
```
The loop is `lorAll`.  `erase` past the end and `resize` to a larger size are
only meaningful when `dist` has at least `nb_bits` bits; the theorems assume so. -/
def limitDistance (dist : Bv) (limit : Nat) (s : P.St) : Bv × P.St :=
  let nb := addressBits limit
  let up := P.lorL (dist.drop nb) s
  lorAll P up.1 (dist.take nb) up.2

/-- The first half of `add_sub`, up to the distance:
```cpp
  // figure out which operand has the bigger exponent
  const bvt exponent_difference=subtract_exponents(unpacked1, unpacked2);
  literalt src2_bigger=exponent_difference.back();
  const bvt bigger_exponent=
    bv_utils.select(src2_bigger, unpacked2.exponent, unpacked1.exponent);
  // swap fractions as needed
  const bvt new_fraction1=
    bv_utils.select(src2_bigger, unpacked2.fraction, unpacked1.fraction);
  const bvt new_fraction2=
    bv_utils.select(src2_bigger, unpacked1.fraction, unpacked2.fraction);
  // compute distance
  const bvt distance=bv_utils.absolute_value(exponent_difference);
  // limit the distance: shifting more than f+3 bits is unnecessary
  const bvt limited_dist=limit_distance(distance, spec.f+3);
```
Returns `src2_bigger`, `bigger_exponent`, `new_fraction1`, `new_fraction2`
and `limited_dist`. -/
def addSubAlign (u1 u2 : UFloat) (s : P.St) : (Lit × Bv × Bv × Bv × Bv) × P.St :=
  let diff := subtractExponents P u1 u2 s
  let s2b := signBit diff.1
  let be := select P s2b u2.exponent u1.exponent diff.2
  let nf1 := select P s2b u2.fraction u1.fraction be.2
  let nf2 := select P s2b u1.fraction u2.fraction nf1.2
  let dist := absoluteValue P diff.1 nf2.2
  let lim := limitDistance P dist.1 (sp.f + 3) dist.2
  ((s2b, be.1, nf1.1, nf2.1, lim.1), lim.2)

/-- The middle of `add_sub`, the aligned operands:
```cpp
  // pad fractions with 2 zeros from below
  const bvt fraction1_padded=
    bv_utils.concatenate(bv_utils.zeros(3), new_fraction1);
  const bvt fraction2_padded=
    bv_utils.concatenate(bv_utils.zeros(3), new_fraction2);
  // shift new_fraction2
  literalt sticky_bit;
  const bvt fraction1_shifted=fraction1_padded;
  const bvt fraction2_shifted=sticky_right_shift(
    fraction2_padded, limited_dist, sticky_bit);
  // sticky bit: or of the bits lost by the right-shift
  bvt fraction2_stickied=fraction2_shifted;
  fraction2_stickied[0]=prop.lor(fraction2_shifted[0], sticky_bit);
  // need to have two extra fraction bits for addition and rounding
  const bvt fraction1_ext=
    bv_utils.zero_extension(fraction1_shifted, fraction1_shifted.size()+2);
  const bvt fraction2_ext=
    bv_utils.zero_extension(fraction2_stickied, fraction2_stickied.size()+2);
```
-/
def addSubShiftStage (nf1 nf2 lim : Bv) (s : P.St) : (Bv × Bv) × P.St :=
  let f1p := concatenate (zeros 3) nf1
  let f2p := concatenate (zeros 3) nf2
  let sh := stickyRightShift P f2p lim s
  let b0 := P.lor (sh.1.1.headD (Lit.const false)) sh.1.2 sh.2
  let f2s := b0.1 :: sh.1.1.tail
  ((zeroExt f1p (f1p.length + 2), zeroExt f2s (f2s.length + 2)), b0.2)

/-- The rest of `add_sub` after the sum: the flags and the sign.
```cpp
  // NaN?
  result.NaN=prop.lor(
      prop.land(prop.land(unpacked1.infinity, unpacked2.infinity),
                prop.lxor(unpacked1.sign, unpacked2.sign)),
      prop.lor(unpacked1.NaN, unpacked2.NaN));
  // infinity?
  result.infinity=prop.land(
      !result.NaN,
      prop.lor(unpacked1.infinity, unpacked2.infinity));
  result.zero=prop.land(
      !prop.lor(result.infinity, result.NaN),
      !prop.lor(result.fraction));
  // sign
  literalt add_sub_sign=
    prop.lxor(prop.lselect(src2_bigger, unpacked2.sign, unpacked1.sign),
              fraction_sign);
  literalt infinity_sign=
    prop.lselect(unpacked1.infinity, unpacked1.sign, unpacked2.sign);
  literalt zero_sign=
    prop.lselect(rounding_mode_bits.round_to_minus_inf,
                 prop.lor(unpacked1.sign, unpacked2.sign),
                 prop.land(unpacked1.sign, unpacked2.sign));
  result.sign=prop.lselect(
    result.infinity,
    infinity_sign,
    prop.lselect(result.zero,
                 zero_sign,
                 add_sub_sign));
```
(the `#if 1` branch).  `fr` is `result.fraction`. -/
def addSubFlags (u1 u2 : UFloat) (s2b fsign : Lit) (fr ex : Bv) (s : P.St) : UFloat × P.St :=
  let a1 := P.land u1.infinity u2.infinity s
  let x1 := P.lxor u1.sign u2.sign a1.2
  let a2 := P.land a1.1 x1.1 x1.2
  let o1 := P.lor u1.NaN u2.NaN a2.2
  let nan := P.lor a2.1 o1.1 o1.2
  let o2 := P.lor u1.infinity u2.infinity nan.2
  let inf := P.land nan.1.not o2.1 o2.2
  let o3 := P.lor inf.1 nan.1 inf.2
  let o4 := P.lorL fr o3.2
  let z := P.land o3.1.not o4.1.not o4.2
  let sl := P.lselect s2b u2.sign u1.sign z.2
  let ass := P.lxor sl.1 fsign sl.2
  let isg := P.lselect u1.infinity u1.sign u2.sign ass.2
  let o5 := P.lor u1.sign u2.sign isg.2
  let a3 := P.land u1.sign u2.sign o5.2
  let zs := P.lselect mb.minusInf o5.1 a3.1 a3.2
  let s1 := P.lselect z.1 zs.1 ass.1 zs.2
  let sg := P.lselect inf.1 isg.1 s1.1 s1.2
  ({ sign := sg.1, infinity := inf.1, zero := z.1, NaN := nan.1, fraction := fr, exponent := ex },
    sg.2)

/-- The part of `add_sub` after the operands are unpacked and the sign of
the second one is flipped for a subtraction:
```cpp
  ...
  // now add/sub them
  literalt subtract_lit=prop.lxor(unpacked1.sign, unpacked2.sign);
  result.fraction=
    bv_utils.add_sub(fraction1_ext, fraction2_ext, subtract_lit);
  // sign of result
  literalt fraction_sign=result.fraction.back();
  result.fraction=bv_utils.absolute_value(result.fraction);
  result.exponent=bigger_exponent;
  // adjust the exponent for the fact that we added two bits to the fraction
  result.exponent=
    bv_utils.add(
      bv_utils.sign_extension(result.exponent, result.exponent.size()+1),
      bv_utils.build_constant(2, result.exponent.size()+1));
  ...
  return round_and_pack(result);
```
-/
def addSubCore (u1 u2 : UFloat) (s : P.St) : Bv × P.St :=
  let al := addSubAlign P sp u1 u2 s
  let sh := addSubShiftStage P al.1.2.2.1 al.1.2.2.2.1 al.1.2.2.2.2 al.2
  let sl := P.lxor u1.sign u2.sign sh.2
  let sum := addSubLit P sh.1.1 sh.1.2 sl.1 sl.2
  let fsign := signBit sum.1
  let fr := absoluteValue P sum.1 sum.2
  let ex := add P (signExt al.1.2.1 (al.1.2.1.length + 1))
    (buildConstant 2 (al.1.2.1.length + 1)) fr.2
  let res := addSubFlags P mb u1 u2 al.1.1 fsign fr.1 ex.1 ex.2
  roundAndPack P sp mb res.1 res.2

/-- `add_sub(src1, src2, subtract)`:
```cpp
  unbiased_floatt unpacked1=unpack(src1);
  unbiased_floatt unpacked2=unpack(src2);
  // subtract?
  if(subtract)
    unpacked2.sign=!unpacked2.sign;
```
and then `addSubCore`. -/
def addSub (subtract : Bool) (src1 src2 : Bv) (s : P.St) : Bv × P.St :=
  let r1 := unpack P sp src1 s
  let r2 := unpack P sp src2 r1.2
  let u2 := if subtract then { r2.1 with sign := r2.1.sign.not } else r2.1
  addSubCore P sp mb r1.1 u2 r2.2

end Floatbv
