/-
Module: `add_sub` of `float_bvt`

Models `float_bvt::subtract_exponents`, `float_bvt::limit_distance` and
`float_bvt::add_sub` (`src/solvers/floatbv/float_bv.cpp`), the `exprt`-level
counterpart of `float_utilst::add_sub`.  The members of the C++ structs are
expressions; here they are their values (see `Impl/Unpack.lean`).  The
`#if 1` branch of the sign computation is modelled.
-/

import FloatBv.Impl.Rounder

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

/-- `float_bvt::subtract_exponents`:
```cpp
  const typecast_exprt extended_exponent1(
    src1.exponent, signedbv_typet(old_width1 + 1));
  const typecast_exprt extended_exponent2(
    src2.exponent, signedbv_typet(old_width2 + 1));
  return minus_exprt(extended_exponent1, extended_exponent2);
```
-/
def subtractExponents (e1 e2 : BV) : BV :=
  (e1.resize true (e1.w + 1)).sub (e2.resize true (e2.w + 1))

/-- `float_bvt::limit_distance`:
```cpp
  std::size_t nb_bits = address_bits(limit);
  std::size_t dist_width=to_unsignedbv_type(dist.type()).get_width();
  if(dist_width<=nb_bits)
    return dist;
  const extractbits_exprt upper_bits(
    dist, nb_bits, unsignedbv_typet(dist_width - nb_bits));
  const equal_exprt upper_bits_zero(
    upper_bits, from_integer(0, upper_bits.type()));
  const extractbits_exprt lower_bits(dist, 0, unsignedbv_typet(nb_bits));
  return if_exprt(
    upper_bits_zero,
    lower_bits,
    unsignedbv_typet(nb_bits).largest_expr());
```
-/
def limitDistance (dist : BV) (limit : Nat) : BV :=
  let nb := addressBits limit
  if dist.w ≤ nb then dist
  else
    let upper := dist.extractbits nb (dist.w - nb)
    if upper = BV.ofNat upper.w 0 then dist.extractbits 0 nb
    else ⟨nb, 2 ^ nb - 1⟩

/-- `float_bvt::add_sub(subtract, op0, op1, rm, spec)`:
```cpp
  unbiased_floatt unpacked1=unpack(op0, spec);
  unbiased_floatt unpacked2=unpack(op1, spec);
  // subtract?
  if(subtract)
    unpacked2.sign=not_exprt(unpacked2.sign);
  // figure out which operand has the bigger exponent
  const exprt exponent_difference=subtract_exponents(unpacked1, unpacked2);
  const sign_exprt src2_bigger(exponent_difference);
  const exprt bigger_exponent=
    if_exprt(src2_bigger, unpacked2.exponent, unpacked1.exponent);
  // swap fractions as needed
  const exprt new_fraction1=
    if_exprt(src2_bigger, unpacked2.fraction, unpacked1.fraction);
  const exprt new_fraction2=
    if_exprt(src2_bigger, unpacked1.fraction, unpacked2.fraction);
  // compute distance
  const exprt distance=
    typecast_exprt(abs_exprt(exponent_difference), unsignedbv_typet(spec.e));
  // limit the distance: shifting more than f+3 bits is unnecessary
  const exprt limited_dist=limit_distance(distance, spec.f+3);
  // pad fractions with 3 zeros from below
  exprt three_zeros=from_integer(0, unsignedbv_typet(3));
  // add 4 to spec.f because unpacked new_fraction has the hidden bit
  const exprt fraction1_padded=
    concatenation_exprt(new_fraction1, three_zeros, unsignedbv_typet(spec.f+4));
  const exprt fraction2_padded=
    concatenation_exprt(new_fraction2, three_zeros, unsignedbv_typet(spec.f+4));
  // shift new_fraction2
  exprt sticky_bit;
  const exprt fraction1_shifted=fraction1_padded;
  const exprt fraction2_shifted=sticky_right_shift(
    fraction2_padded, limited_dist, sticky_bit);
  // sticky bit: 'or' of the bits lost by the right-shift
  const bitor_exprt fraction2_stickied(
    fraction2_shifted,
    concatenation_exprt(
      from_integer(0, unsignedbv_typet(spec.f + 3)),
      sticky_bit,
      fraction2_shifted.type()));
  // need to have two extra fraction bits for addition and rounding
  const exprt fraction1_ext=
    typecast_exprt(fraction1_shifted, unsignedbv_typet(spec.f+4+2));
  const exprt fraction2_ext=
    typecast_exprt(fraction2_stickied, unsignedbv_typet(spec.f+4+2));
  unbiased_floatt result;
  // now add/sub them
  const notequal_exprt subtract_lit(unpacked1.sign, unpacked2.sign);
  result.fraction=
    if_exprt(subtract_lit,
      minus_exprt(fraction1_ext, fraction2_ext),
      plus_exprt(fraction1_ext, fraction2_ext));
  // sign of result
  std::size_t width=to_bitvector_type(result.fraction.type()).get_width();
  const sign_exprt fraction_sign(
    typecast_exprt(result.fraction, signedbv_typet(width)));
  result.fraction=
    typecast_exprt(
      abs_exprt(typecast_exprt(result.fraction, signedbv_typet(width))),
      unsignedbv_typet(width));
  result.exponent=bigger_exponent;
  // adjust the exponent for the fact that we added two bits to the fraction
  result.exponent=
    plus_exprt(typecast_exprt(result.exponent, signedbv_typet(spec.e+1)),
               from_integer(2, signedbv_typet(spec.e+1)));
  // NaN?
  result.NaN=or_exprt(
      and_exprt(and_exprt(unpacked1.infinity, unpacked2.infinity),
                notequal_exprt(unpacked1.sign, unpacked2.sign)),
      or_exprt(unpacked1.NaN, unpacked2.NaN));
  // infinity?
  result.infinity=and_exprt(
      not_exprt(result.NaN),
      or_exprt(unpacked1.infinity, unpacked2.infinity));
  // zero?
  result.zero=
    and_exprt(
      not_exprt(or_exprt(result.infinity, result.NaN)),
      equal_exprt(
        result.fraction,
        from_integer(0, result.fraction.type())));
  // sign
  const notequal_exprt add_sub_sign(
    if_exprt(src2_bigger, unpacked2.sign, unpacked1.sign), fraction_sign);
  const if_exprt infinity_sign(
    unpacked1.infinity, unpacked1.sign, unpacked2.sign);
  rounding_mode_bitst rounding_mode_bits(rm);
  const if_exprt zero_sign(
    rounding_mode_bits.round_to_minus_inf,
    or_exprt(unpacked1.sign, unpacked2.sign),
    and_exprt(unpacked1.sign, unpacked2.sign));
  result.sign=if_exprt(
    result.infinity,
    infinity_sign,
    if_exprt(result.zero,
             zero_sign,
             add_sub_sign));
  return rounder(result, rm, spec);
```
`addSubUFloat` is everything after the unpacking (and the sign flip of a subtraction)
and before `rounder`. -/
def addSubUFloat (u1 u2 : UFloat) (b : RMBits) : UFloat :=
  let diff := subtractExponents u1.exponent u2.exponent
  let src2Bigger := diff.sign
  let biggerExp := if src2Bigger then u2.exponent else u1.exponent
  let nf1 := if src2Bigger then u2.fraction else u1.fraction
  let nf2 := if src2Bigger then u1.fraction else u2.fraction
  let distance := diff.abs.resize true sp.e
  let limited := limitDistance distance (sp.f + 3)
  let f1p := BV.concat nf1 (BV.ofNat 3 0)
  let f2p := BV.concat nf2 (BV.ofNat 3 0)
  let sh := stickyRightShift f2p limited
  let f2s := sh.1.bor (BV.concat (BV.ofNat (sp.f + 3) 0) (BV.ofBool sh.2))
  let f1e := f1p.resize false (sp.f + 4 + 2)
  let f2e := f2s.resize false (sp.f + 4 + 2)
  let subLit := u1.sign != u2.sign
  let fr0 := if subLit then f1e.sub f2e else f1e.add f2e
  let fracSign := fr0.sign
  let fr := fr0.abs
  let ex := (biggerExp.resize true (sp.e + 1)).add (BV.ofInt (sp.e + 1) 2)
  let nan := (u1.infinity && u2.infinity && (u1.sign != u2.sign)) || (u1.NaN || u2.NaN)
  let inf := !nan && (u1.infinity || u2.infinity)
  let zero := !(inf || nan) && decide (fr = BV.ofNat fr.w 0)
  let addSubSign := (if src2Bigger then u2.sign else u1.sign) != fracSign
  let infSign := if u1.infinity then u1.sign else u2.sign
  let zeroSign := if b.minusInf then u1.sign || u2.sign else u1.sign && u2.sign
  { sign := if inf then infSign else if zero then zeroSign else addSubSign
    infinity := inf, zero := zero, NaN := nan, fraction := fr, exponent := ex }

/-- The unpacked operands of `add_sub`: the second one with its sign flipped
for a subtraction. -/
def addSubUnpacked (subtract : Bool) (op0 op1 rm : BV) : UFloat :=
  let u2 := unpack sp op1
  addSubUFloat sp (unpack sp op0) (if subtract then { u2 with sign := !u2.sign } else u2)
    (RMBits.get rm)

/-- `float_bvt::add_sub`, including the final `rounder(result, rm, spec)`. -/
def addSub (subtract : Bool) (op0 op1 rm : BV) : BV :=
  rounder sp (RMBits.get rm) (addSubUnpacked sp subtract op0 op1 rm)

end FloatBv
