/-
Module: The rounder: `round_and_pack` and its parts

Models `normalization_shift` (the `#else` branch; the `#if 0` quadratic
variant is dead), `denormalization_shift` (the `#if 1` branches),
`sticky_right_shift`, `fraction_rounding_decision`, `round_fraction` (the
`#else` branch), `round_exponent` (the `#if 1` branch), `rounder` and
`round_and_pack` (`src/solvers/floatbv/float_utils.cpp`).

`rounding_mode_bits` is a member of `float_utilst`; the model passes it as
`mb`.
-/

import Floatbv.Impl.Unpack
import Floatbv.Spec.Round

namespace Floatbv

open Flattening

variable (P : PropIface) (sp : FSpec) (mb : ModeBits)

/-- `address_bits(n)` (`src/util/arith_tools.cpp`): the least `k ≥ 1` with
`2^k ≥ n`. -/
def addressBits (n : Nat) : Nat := if n ≤ 2 then 1 else Nat.log2 (n - 1) + 1

/-- The stages of `normalization_shift`, from `d` down to `0`:
```cpp
  for(int d=depth-1; d>=0; d--)
  {
    std::size_t distance=(1<<d);
    const bvt prefix=bv_utils.extract_msb(fraction, distance);
    literalt prefix_is_zero=bv_utils.is_zero(prefix);
    const bvt shifted=
      bv_utils.shift(fraction, bv_utilst::shiftt::SHIFT_LEFT, distance);
    fraction=
      bv_utils.select(prefix_is_zero, shifted, fraction);
    exponent_delta[d]=prefix_is_zero;
  }
```
Returns the fraction and the `prefix_is_zero` literals, highest stage
first. -/
def normStages : Nat → Bv → P.St → (Bv × List Lit) × P.St
  | 0, fr, s => ((fr, []), s)
  | d + 1, fr, s =>
    let z := isZero P (extractMsb fr (2 ^ d)) s
    let r := select P z.1 (shiftConst fr .left (2 ^ d)) fr z.2
    let rest := normStages d r.1 r.2
    ((rest.1.1, z.1 :: rest.1.2), rest.2)

/-- `normalization_shift(fraction, exponent)`, returning both:
```cpp
  std::size_t depth = address_bits(fraction.size());
  exponent =
    bv_utils.sign_extension(exponent, std::max(depth, exponent.size() + 1));
  bvt exponent_delta=bv_utils.zeros(exponent.size());
  std::size_t max_distance = 1 << (depth - 1);
  if(fraction.size() < max_distance)
    fraction = bv_utils.zero_extension(fraction, max_distance);
  ... normStages ...
  exponent=bv_utils.sub(exponent, exponent_delta);
```
`exponent_delta` has the `prefix_is_zero` literal of stage `d` at bit
`d`, and false above `depth`. -/
def normalizationShift (fr ex : Bv) (s : P.St) : (Bv × Bv) × P.St :=
  let depth := addressBits fr.length
  let ex1 := signExt ex (max depth (ex.length + 1))
  let maxDist := 2 ^ (depth - 1)
  let fr1 := if fr.length < maxDist then zeroExt fr maxDist else fr
  let st := normStages P depth fr1 s
  let delta := st.1.2.reverse ++ zeros (ex1.length - depth)
  let e := sub P ex1 delta st.2
  ((st.1.1, e.1), e.2)

/-- `sticky_right_shift(op, dist, sticky)`, returning `(result, sticky)`:
```cpp
  std::size_t d=1;
  bvt result=op;
  sticky=const_literal(false);
  for(std::size_t stage=0; stage<dist.size(); stage++)
  {
    if(dist[stage]!=const_literal(false))
    {
      bvt tmp=bv_utils.shift(result, bv_utilst::shiftt::SHIFT_LRIGHT, d);
      bvt lost_bits;
      if(d<=result.size())
        lost_bits=bv_utils.extract(result, 0, d-1);
      else
        lost_bits=result;
      sticky=prop.lor(
          prop.land(dist[stage], prop.lor(lost_bits)),
          sticky);
      result=bv_utils.select(dist[stage], tmp, result);
    }
    d=d<<1;
  }
```
`d` is a `std::size_t`, as in `bv_utilst::shift`; the model uses
`stageDistance`. -/
def stickyStages : List Lit → Nat → Bv → Lit → P.St → (Bv × Lit) × P.St
  | [], _, r, st, s => ((r, st), s)
  | l :: ls, j, r, st, s =>
    if l ≠ Lit.const false then
      let d := stageDistance j
      let lost := if d ≤ r.length then extract r 0 (d - 1) else r
      let lo := P.lorL lost s
      let la := P.land l lo.1 lo.2
      let st' := P.lor la.1 st la.2
      let r' := select P l (shiftConst r .lright d) r st'.2
      stickyStages ls (j + 1) r'.1 st'.1 r'.2
    else stickyStages ls (j + 1) r st s

def stickyRightShift (op dist : Bv) (s : P.St) : (Bv × Lit) × P.St :=
  stickyStages P dist 0 op (Lit.const false) s

/-- `denormalization_shift(fraction, exponent)`, returning both:
```cpp
  exponent=bv_utils.sign_extension(exponent, exponent.size() + 1);
  bvt distance=bv_utils.sub(
    bv_utils.build_constant(-bias+1, exponent.size()), exponent);
  literalt denormal=prop.land(
    !distance.back(),
    !bv_utils.is_zero(distance));
  if(fraction.size() < (spec.f + 3))
  {
    fraction=
      bv_utils.concatenate(bv_utils.zeros((spec.f + 3) - fraction.size()),
                           fraction);
  }
  bvt denormalisedFraction=fraction;
  literalt sticky_bit=const_literal(false);
  denormalisedFraction =
    sticky_right_shift(fraction, distance, sticky_bit);
  denormalisedFraction[0]=prop.lor(denormalisedFraction[0], sticky_bit);
  fraction=
    bv_utils.select(
      denormal,
      denormalisedFraction,
      fraction);
  exponent=
    bv_utils.select(denormal,
      bv_utils.build_constant(-bias, exponent.size()),
      exponent);
```
-/
def denormalizationShift (fr ex : Bv) (s : P.St) : (Bv × Bv) × P.St :=
  let ex1 := signExt ex (ex.length + 1)
  let dist := sub P (buildConstant (1 - (sp.bias : Int)) ex1.length) ex1 s
  let z := isZero P dist.1 dist.2
  let den := P.land (signBit dist.1).not z.1.not z.2
  let fr1 := if fr.length < sp.f + 3 then concatenate (zeros (sp.f + 3 - fr.length)) fr else fr
  let sh := stickyRightShift P fr1 dist.1 den.2
  let b0 := P.lor (sh.1.1.headD (Lit.const false)) sh.1.2 sh.2
  let dfr := b0.1 :: sh.1.1.tail
  let fr2 := select P den.1 dfr fr1 b0.2
  let ex2 := select P den.1 (buildConstant (-(sp.bias : Int)) ex1.length) ex1 fr2.2
  ((fr2.1, ex2.1), ex2.2)

/-- `fraction_rounding_decision(dest_bits, sign, fraction)`:
```cpp
  std::size_t extra_bits=fraction.size()-dest_bits;
  literalt sticky_bit=const_literal(false);
  if(extra_bits>=2)
  {
    bvt tail=bv_utils.extract(fraction, 0, extra_bits-2);
    sticky_bit=prop.lor(tail);
  }
  literalt rounding_bit=fraction[extra_bits-1];
  literalt rounding_least=fraction[extra_bits];
  literalt round_to_even=
    prop.land(rounding_bit,
              prop.lor(rounding_least, sticky_bit));
  literalt round_to_plus_inf=
    prop.land(!sign,
              prop.lor(rounding_bit, sticky_bit));
  literalt round_to_minus_inf=
    prop.land(sign,
              prop.lor(rounding_bit, sticky_bit));
  literalt round_to_zero=
    const_literal(false);
  literalt round_to_away = rounding_bit;
  return prop.lselect(rounding_mode_bits.round_to_even, round_to_even,
         prop.lselect(rounding_mode_bits.round_to_plus_inf, round_to_plus_inf,
         prop.lselect(rounding_mode_bits.round_to_minus_inf, round_to_minus_inf,
         prop.lselect(rounding_mode_bits.round_to_zero, round_to_zero,
         prop.lselect(rounding_mode_bits.round_to_away, round_to_away,
           prop.new_variable()))))); // otherwise non-det
```
-/
def fractionRoundingDecision (destBits : Nat) (sign : Lit) (fr : Bv) (s : P.St) :
    Lit × P.St :=
  let extra := fr.length - destBits
  let sticky : Lit × P.St :=
    if 2 ≤ extra then P.lorL (extract fr 0 (extra - 2)) s else (Lit.const false, s)
  let rbit := litAt fr (extra - 1)
  let lsb := litAt fr extra
  let o1 := P.lor lsb sticky.1 sticky.2
  let rte := P.land rbit o1.1 o1.2
  let o2 := P.lor rbit sticky.1 rte.2
  let rpi := P.land sign.not o2.1 o2.2
  let o3 := P.lor rbit sticky.1 rpi.2
  let rmi := P.land sign o3.1 o3.2
  let nd := P.newVariable rmi.2
  let s5 := P.lselect mb.away rbit nd.1 nd.2
  let s4 := P.lselect mb.zero (Lit.const false) s5.1 s5.2
  let s3 := P.lselect mb.minusInf rmi.1 s4.1 s4.2
  let s2 := P.lselect mb.plusInf rpi.1 s3.1 s3.2
  P.lselect mb.even rte.1 s2.1 s2.2

/-- `round_fraction(result)` (the `#else` branch):
```cpp
  std::size_t fraction_size=spec.f+1;
  if(result.fraction.size()<fraction_size)
  {
    std::size_t padding=fraction_size-result.fraction.size();
    result.fraction=bv_utils.concatenate(
      bv_utils.zeros(padding),
      result.fraction);
  }
  else if(result.fraction.size()==fraction_size) // it stays
  {
  }
  else
  {
    std::size_t extra_bits=result.fraction.size()-fraction_size;
    literalt increment=fraction_rounding_decision(
      fraction_size, result.sign, result.fraction);
    result.fraction=bv_utils.extract(
      result.fraction, extra_bits, result.fraction.size()-1);
    literalt oldMSB=result.fraction.back();
    result.fraction=bv_utils.incrementer(result.fraction, increment);
    literalt overflow=prop.land(oldMSB, neg(result.fraction.back()));
    literalt subnormal_to_normal=
      prop.land(neg(oldMSB), result.fraction.back());
    result.exponent=
      bv_utils.incrementer(result.exponent,
                           prop.lor(overflow, subnormal_to_normal));
    result.fraction.back()=prop.lor(result.fraction.back(), overflow);
  }
```
-/
def roundFraction (u : UFloat) (s : P.St) : UFloat × P.St :=
  let fs := sp.f + 1
  if u.fraction.length < fs then
    ({ u with fraction := concatenate (zeros (fs - u.fraction.length)) u.fraction }, s)
  else if u.fraction.length = fs then (u, s)
  else
    let extra := u.fraction.length - fs
    let inc := fractionRoundingDecision P mb fs u.sign u.fraction s
    let fr := extract u.fraction extra (u.fraction.length - 1)
    let oldMSB := signBit fr
    let fr1 := incrementer P fr inc.1 inc.2
    let newMSB := signBit fr1.1.1
    let ov := P.land oldMSB newMSB.not fr1.2
    let s2n := P.land oldMSB.not newMSB ov.2
    let c := P.lor ov.1 s2n.1 s2n.2
    let ex := incrementer P u.exponent c.1 c.2
    let top := P.lor newMSB ov.1 ex.2
    ({ u with fraction := fr1.1.1.dropLast ++ [top.1], exponent := ex.1.1 }, top.2)

/-- `round_exponent(result)` (the `#if 1` branch):
```cpp
  if(result.exponent.size() == spec.e) // it stays
  {
  }
  else
  {
    bvt old_exponent=result.exponent;
    result.exponent.resize(spec.e);
    bvt max_exponent=
      bv_utils.build_constant(
        spec.max_exponent()-spec.bias(), old_exponent.size());
    literalt exponent_too_large=
      prop.land(
        !bv_utils.signed_less_than(old_exponent, max_exponent),
        !bv_utils.is_zero(result.fraction));
    literalt overflow_to_inf=
      prop.lor(rounding_mode_bits.round_to_even,
      prop.lor(prop.land(rounding_mode_bits.round_to_plus_inf,
                         !result.sign),
               prop.land(rounding_mode_bits.round_to_minus_inf,
                         result.sign)));
    literalt set_to_max=
      prop.land(exponent_too_large, !overflow_to_inf);
    bvt largest_normal_exponent=
      bv_utils.build_constant(
        spec.max_exponent()-(spec.bias() + 1), result.exponent.size());
    result.exponent=
      bv_utils.select(set_to_max, largest_normal_exponent, result.exponent);
    result.fraction=
      bv_utils.select(set_to_max,
                      bv_utils.inverted(bv_utils.zeros(result.fraction.size())),
                      result.fraction);
    result.infinity=prop.lor(result.infinity,
                             prop.land(exponent_too_large,
                                       overflow_to_inf));
  }
```
`overflow_to_inf` omits `round_to_away`: see finding G1 in `AUDIT.md`. -/
def roundExponent (u : UFloat) (s : P.St) : UFloat × P.St :=
  if u.exponent.length = sp.e then (u, s)
  else
    let old := u.exponent
    let maxE := buildConstant ((sp.maxExp : Int) - sp.bias) old.length
    let slt := signedLessThan P old maxE s
    let z := isZero P u.fraction slt.2
    let tooLarge := P.land slt.1.not z.1.not z.2
    let a1 := P.land mb.plusInf u.sign.not tooLarge.2
    let a2 := P.land mb.minusInf u.sign a1.2
    let o1 := P.lor a1.1 a2.1 a2.2
    let oti := P.lor mb.even o1.1 o1.2
    let stm := P.land tooLarge.1 oti.1.not oti.2
    let largest := buildConstant ((sp.maxExp : Int) - (sp.bias + 1)) sp.e
    let ex := select P stm.1 largest (old.take sp.e) stm.2
    let fr := select P stm.1 (inverted (zeros u.fraction.length)) u.fraction ex.2
    let i1 := P.land tooLarge.1 oti.1 fr.2
    let inf := P.lor u.infinity i1.1 i1.2
    ({ u with exponent := ex.1, fraction := fr.1, infinity := inf.1 }, inf.2)

/-- `rounder(src)`:
```cpp
  bvt aligned_fraction=src.fraction,
      aligned_exponent=src.exponent;
  {
    std::size_t exponent_bits = std::max(address_bits(spec.f), spec.e) + 1;
    if(aligned_exponent.size()<exponent_bits)
    {
      aligned_exponent=
        bv_utils.sign_extension(aligned_exponent, exponent_bits);
    }
  }
  normalization_shift(aligned_fraction, aligned_exponent);
  denormalization_shift(aligned_fraction, aligned_exponent);
  unbiased_floatt result;
  result.fraction=aligned_fraction;
  result.exponent=aligned_exponent;
  result.sign=src.sign;
  result.NaN=src.NaN;
  result.infinity=src.infinity;
  round_fraction(result);
  round_exponent(result);
```
`result.zero` keeps its default, `const_literal(false)`. -/
def rounder (u : UFloat) (s : P.St) : UFloat × P.St :=
  let eb := max (addressBits sp.f) sp.e + 1
  let ex0 := if u.exponent.length < eb then signExt u.exponent eb else u.exponent
  let n := normalizationShift P u.fraction ex0 s
  let d := denormalizationShift P sp n.1.1 n.1.2 n.2
  let r : UFloat := { fraction := d.1.1, exponent := d.1.2, sign := u.sign, NaN := u.NaN,
                      infinity := u.infinity }
  let rf := roundFraction P sp mb r d.2
  roundExponent P sp mb rf.1 rf.2

/-- `round_and_pack(src)`, `pack(bias(rounder(src)))`. -/
def roundAndPack (u : UFloat) (s : P.St) : Bv × P.St :=
  let r := rounder P sp mb u s
  let b := bias P sp r.1 r.2
  pack P sp b.1 b.2

end Floatbv
