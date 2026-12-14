/-
Module: The rounder of `float_bvt`: `rounder` and its parts

Models `normalization_shift`, `denormalization_shift` (the `#if 1`
branches), `sticky_right_shift`, `fraction_rounding_decision`,
`round_fraction` (the `#else` branch), `round_exponent` (the `#if 1`
branch), `bias`, `add_bias`, `pack` and `rounder` of
`src/solvers/floatbv/float_bv.cpp`.  It is the `exprt`-level twin of
`../floatbv/Floatbv/Impl/Rounder.lean`, which models `float_utilst`; the
operators are those of `Spec/ExprSem.lean`.  The rounding mode operand is
only used through the five comparisons `rounding_mode_bitst` (`RMBits`).

The `INVARIANT`s and `PRECONDITION`s of the C++ are not checked by the
model; `Proof/Rounder*.lean` states them as hypotheses where they are not
implied.
-/

import FloatBv.Impl.Unpack
import FloatBv.Impl.ToInteger

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

/-- `float_bvt::biased_floatt`, as values. -/
structure BFloat where
  sign : Bool
  infinity : Bool
  NaN : Bool
  fraction : BV
  exponent : BV

/-- The stages of the loop of `normalization_shift`, from stage `d - 1`
down to `0`:
```cpp
  for(int d=depth-1; d>=0; d--)
  {
    unsigned distance=(1<<d);
    const extractbits_exprt prefix(
      fraction, fraction_bits - distance, unsignedbv_typet(distance));
    const equal_exprt prefix_is_zero(prefix, from_integer(0, prefix.type()));
    const shl_exprt shifted(fraction, distance);
    fraction=
      if_exprt(prefix_is_zero, shifted, fraction);
    exponent_delta=
      bitor_exprt(exponent_delta,
        shl_exprt(typecast_exprt(prefix_is_zero, exponent_delta.type()), d));
  }
```
-/
def normLoop : Nat → BV → BV → BV × BV
  | 0, fr, dl => (fr, dl)
  | d + 1, fr, dl =>
    let distance := 2 ^ d
    let pre := fr.extractbits (fr.w - distance) distance
    let pz := decide (pre = BV.ofNat distance 0)
    let fr' := if pz then fr.shl distance else fr
    let dl' := dl.bor ((BV.ofBool pz |>.resize false dl.w).shl d)
    normLoop d fr' dl'

/-- `normalization_shift(fraction, exponent)`, returning both:
```cpp
  std::size_t depth = address_bits(fraction_bits);
  const std::size_t extended_exponent_bits = std::max(depth, exponent_bits + 1);
  exponent = typecast_exprt{exponent, signedbv_typet{extended_exponent_bits}};
  exprt exponent_delta=from_integer(0, exponent.type());
  ... normLoop ...
  exponent=minus_exprt(exponent, exponent_delta);
```
-/
def normalizationShift (fr ex : BV) : BV × BV :=
  let depth := addressBits fr.w
  let ext := max depth (ex.w + 1)
  let ex1 := ex.resize true ext
  let r := normLoop depth fr (BV.ofNat ext 0)
  (r.1, ex1.sub r.2)

/-- The stages of `sticky_right_shift`; `j` is the stage, `d = 2^j`:
```cpp
  for(std::size_t stage=0; stage<dist_width; stage++)
  {
    const lshr_exprt tmp(result, d);
    exprt lost_bits;
    if(d<=width)
      lost_bits = extractbits_exprt(result, 0, unsignedbv_typet(d));
    else
      lost_bits=result;
    const extractbit_exprt dist_bit(dist, stage);
    sticky=
      or_exprt(
        and_exprt(
          dist_bit,
          notequal_exprt(lost_bits, from_integer(0, lost_bits.type()))),
        sticky);
    result=if_exprt(dist_bit, tmp, result);
    d=d<<1;
  }
```
-/
def stickyLoop (dist : BV) : Nat → Nat → BV → Bool → BV × Bool
  | 0, _, r, st => (r, st)
  | k + 1, j, r, st =>
    let d := 2 ^ j
    let tmp := r.lshr d
    let lost := if d ≤ r.w then r.extractbits 0 d else r
    let db := dist.extractbit j
    let st' := (db && decide (lost.v ≠ 0)) || st
    let r' := if db then tmp else r
    stickyLoop dist k (j + 1) r' st'

/-- `sticky_right_shift(op, dist, sticky)`, returning `(result, sticky)`. -/
def stickyRightShift (op dist : BV) : BV × Bool :=
  stickyLoop dist dist.w 0 op false

/-- `denormalization_shift(fraction, exponent)`, returning both:
```cpp
  exponent=typecast_exprt(exponent, signedbv_typet(exponent_bits+1));
  const minus_exprt distance(from_integer(-bias + 1, exponent.type()), exponent);
  const and_exprt denormal(
    not_exprt(sign_exprt(distance)),
    notequal_exprt(distance, from_integer(0, distance.type())));
  if(fraction_bits < spec.f+3)
  {
    fraction=
      concatenation_exprt(
        fraction, unsignedbv_typet(spec.f + 3 - fraction_bits).zero_expr(),
        unsignedbv_typet(spec.f+3));
  }
  exprt denormalisedFraction = fraction;
  exprt sticky_bit = false_exprt();
  denormalisedFraction =
    sticky_right_shift(fraction, distance, sticky_bit);
  denormalisedFraction=
    bitor_exprt(denormalisedFraction,
      typecast_exprt(sticky_bit, denormalisedFraction.type()));
  fraction=
    if_exprt(denormal, denormalisedFraction, fraction);
  exponent=
    if_exprt(denormal, from_integer(-bias, exponent.type()), exponent);
```
-/
def denormalizationShift (fr ex : BV) : BV × BV :=
  let ex1 := ex.resize true (ex.w + 1)
  let distance := (BV.ofInt ex1.w (1 - (sp.bias : Int))).sub ex1
  let denormal := !distance.isNeg && decide (distance ≠ BV.ofNat distance.w 0)
  let fr1 :=
    if fr.w < sp.f + 3 then BV.concat fr (BV.ofNat (sp.f + 3 - fr.w) 0) else fr
  let sh := stickyRightShift fr1 distance
  let dfr := sh.1.bor ((BV.ofBool sh.2).resize false sh.1.w)
  (if denormal then dfr else fr1,
   if denormal then BV.ofInt ex1.w (-(sp.bias : Int)) else ex1)

/-- `fraction_rounding_decision(dest_bits, sign, fraction, rounding_mode_bits)`:
```cpp
  std::size_t extra_bits=fraction_bits-dest_bits;
  exprt sticky_bit=false_exprt();
  if(extra_bits>=2)
  {
    const extractbits_exprt tail(
      fraction, 0, unsignedbv_typet(extra_bits - 2 + 1));
    sticky_bit=notequal_exprt(tail, from_integer(0, tail.type()));
  }
  const extractbit_exprt rounding_bit(fraction, extra_bits - 1);
  const extractbit_exprt rounding_least(fraction, extra_bits);
  const and_exprt round_to_even(
    rounding_bit, or_exprt(rounding_least, sticky_bit));
  const and_exprt round_to_plus_inf(
    not_exprt(sign), or_exprt(rounding_bit, sticky_bit));
  const and_exprt round_to_minus_inf(sign, or_exprt(rounding_bit, sticky_bit));
  false_exprt round_to_zero;
  const auto round_to_away = rounding_bit;
  return if_exprt(rounding_mode_bits.round_to_even, round_to_even,
         if_exprt(rounding_mode_bits.round_to_plus_inf, round_to_plus_inf,
         if_exprt(rounding_mode_bits.round_to_minus_inf, round_to_minus_inf,
         if_exprt(rounding_mode_bits.round_to_zero, round_to_zero,
         if_exprt(rounding_mode_bits.round_to_away, round_to_away,
           false_exprt())))));
```
-/
def fractionRoundingDecision (b : RMBits) (destBits : Nat) (sign : Bool) (fr : BV) : Bool :=
  let extra := fr.w - destBits
  let sticky :=
    if 2 ≤ extra then decide ((fr.extractbits 0 (extra - 2 + 1)).v ≠ 0) else false
  let rbit := fr.extractbit (extra - 1)
  let lsb := fr.extractbit extra
  if b.even then rbit && (lsb || sticky)
  else if b.plusInf then !sign && (rbit || sticky)
  else if b.minusInf then sign && (rbit || sticky)
  else if b.zero then false
  else if b.away then rbit
  else false

/-- `round_fraction(result, rounding_mode_bits, spec)` (the `#else`
branch):
```cpp
  std::size_t fraction_size=spec.f+1;
  if(result_fraction_size<fraction_size)
  {
    std::size_t padding=fraction_size-result_fraction_size;
    result.fraction=concatenation_exprt(
      result.fraction,
      unsignedbv_typet(padding).zero_expr(),
      unsignedbv_typet(fraction_size));
  }
  else if(result_fraction_size==fraction_size) // it stays
  {
  }
  else
  {
    std::size_t extra_bits=result_fraction_size-fraction_size;
    exprt increment=fraction_rounding_decision(
      fraction_size, result.sign, result.fraction, rounding_mode_bits);
    result.fraction = extractbits_exprt(
      result.fraction, extra_bits, unsignedbv_typet(fraction_size));
    const extractbit_exprt old_msb(result.fraction, fraction_size - 1);
    result.fraction=
      plus_exprt(result.fraction,
                 typecast_exprt(increment, result.fraction.type()));
    const extractbit_exprt new_msb(result.fraction, fraction_size - 1);
    const and_exprt overflow(old_msb, not_exprt(new_msb));
    const and_exprt subnormal_to_normal(not_exprt(old_msb), new_msb);
    result.exponent=
      plus_exprt(
        result.exponent,
        if_exprt(
          or_exprt(overflow, subnormal_to_normal),
          from_integer(1, result.exponent.type()),
          from_integer(0, result.exponent.type())));
    result.fraction=bitor_exprt(
      result.fraction,
      if_exprt(overflow,
               from_integer(
                 power(2, fraction_size - 1), result.fraction.type()),
               from_integer(0, result.fraction.type())));
  }
```
-/
def roundFraction (b : RMBits) (u : UFloat) : UFloat :=
  let fs := sp.f + 1
  if u.fraction.w < fs then
    { u with fraction := BV.concat u.fraction (BV.ofNat (fs - u.fraction.w) 0) }
  else if u.fraction.w = fs then u
  else
    let extra := u.fraction.w - fs
    let inc := fractionRoundingDecision b fs u.sign u.fraction
    let fr0 := u.fraction.extractbits extra fs
    let oldMsb := fr0.extractbit (fs - 1)
    let fr1 := fr0.add ((BV.ofBool inc).resize false fs)
    let newMsb := fr1.extractbit (fs - 1)
    let overflow := oldMsb && !newMsb
    let s2n := !oldMsb && newMsb
    let ex := u.exponent.add
      (if overflow || s2n then BV.ofInt u.exponent.w 1 else BV.ofInt u.exponent.w 0)
    let fr2 := fr1.bor (if overflow then BV.ofNat fs (2 ^ (fs - 1)) else BV.ofNat fs 0)
    { u with fraction := fr2, exponent := ex }

/-- `round_exponent(result, rounding_mode_bits, spec)` (the `#if 1`
branch):
```cpp
  if(result_exponent_size == spec.e) // it stays
  {
  }
  else
  {
    exprt old_exponent=result.exponent;
    result.exponent =
      extractbits_exprt(result.exponent, 0, signedbv_typet(spec.e));
    exprt max_exponent=
      from_integer(
        spec.max_exponent()-spec.bias(), old_exponent.type());
    const and_exprt exponent_too_large(
      binary_relation_exprt(old_exponent, ID_ge, max_exponent),
      notequal_exprt(result.fraction, from_integer(0, result.fraction.type())));
    const or_exprt overflow_to_inf(
      rounding_mode_bits.round_to_even,
      or_exprt(
        and_exprt(rounding_mode_bits.round_to_plus_inf, not_exprt(result.sign)),
        and_exprt(rounding_mode_bits.round_to_minus_inf, result.sign)));
    const and_exprt set_to_max(exponent_too_large, not_exprt(overflow_to_inf));
    exprt largest_normal_exponent=
      from_integer(
        spec.max_exponent()-(spec.bias() + 1), result.exponent.type());
    result.exponent=
      if_exprt(set_to_max, largest_normal_exponent, result.exponent);
    result.fraction=
      if_exprt(set_to_max,
               to_unsignedbv_type(result.fraction.type()).largest_expr(),
               result.fraction);
    result.infinity=or_exprt(result.infinity,
                             and_exprt(exponent_too_large,
                                       overflow_to_inf));
  }
```
`overflow_to_inf` omits `round_to_away`: finding G1 of `AUDIT.md`. -/
def roundExponent (b : RMBits) (u : UFloat) : UFloat :=
  if u.exponent.w = sp.e then u
  else
    let old := u.exponent
    let ex0 := old.extractbits 0 sp.e
    let maxE := BV.ofInt old.w ((sp.maxExp : Int) - sp.bias)
    let tooLarge := old.sge maxE && decide (u.fraction.v ≠ 0)
    let oti := b.even || ((b.plusInf && !u.sign) || (b.minusInf && u.sign))
    let stm := tooLarge && !oti
    { u with
      exponent := if stm then BV.ofInt sp.e ((sp.maxExp : Int) - (sp.bias + 1)) else ex0
      fraction := if stm then ⟨u.fraction.w, 2 ^ u.fraction.w - 1⟩ else u.fraction
      infinity := u.infinity || (tooLarge && oti) }

/-- `float_bvt::add_bias`:
```cpp
  typet t=unsignedbv_typet(spec.e);
  return plus_exprt(typecast_exprt(src, t), from_integer(spec.bias(), t));
```
-/
def addBias (src : BV) : BV := (src.resize true sp.e).add (BV.ofNat sp.e sp.bias)

/-- `float_bvt::bias`:
```cpp
  result.exponent=add_bias(src.exponent, spec);
  const extractbit_exprt hidden_bit(src.fraction, spec.f);
  const not_exprt denormal(hidden_bit);
  result.fraction =
    extractbits_exprt(src.fraction, 0, unsignedbv_typet(spec.f));
  result.exponent=
    if_exprt(denormal, from_integer(0, result.exponent.type()),
             result.exponent);
```
-/
def bias (src : UFloat) : BFloat where
  sign := src.sign
  NaN := src.NaN
  infinity := src.infinity
  fraction := src.fraction.extractbits 0 sp.f
  exponent :=
    if !src.fraction.extractbit sp.f then BV.ofNat sp.e 0 else addBias sp src.exponent

/-- `float_bvt::pack`:
```cpp
  const if_exprt sign_bit(src.NaN, false_exprt(), src.sign);
  const if_exprt fraction(
    src.NaN,
    from_integer(1, src.fraction.type()),
    if_exprt(src.infinity, from_integer(0, src.fraction.type()), src.fraction));
  const or_exprt infinity_or_NaN(src.NaN, src.infinity);
  const if_exprt exponent(
    infinity_or_NaN, from_integer(-1, src.exponent.type()), src.exponent);
  return typecast_exprt(
    concatenation_exprt(
      {std::move(sign_bit), std::move(exponent), std::move(fraction)},
      bv_typet(spec.f + spec.e + 1)),
    spec.to_type());
```
-/
def pack (src : BFloat) : BV :=
  let sgn := if src.NaN then false else src.sign
  let fr := if src.NaN then BV.ofNat src.fraction.w 1
    else if src.infinity then BV.ofNat src.fraction.w 0 else src.fraction
  let ex := if src.NaN || src.infinity then BV.ofInt src.exponent.w (-1) else src.exponent
  BV.concatList [BV.ofBool sgn, ex, fr]

/-- `float_bvt::rounder`:
```cpp
  exprt aligned_fraction=src.fraction,
        aligned_exponent=src.exponent;
  {
    std::size_t exponent_bits = std::max(address_bits(spec.f), spec.e) + 1;
    if(to_signedbv_type(aligned_exponent.type()).get_width()<exponent_bits)
      aligned_exponent=
        typecast_exprt(aligned_exponent, signedbv_typet(exponent_bits));
  }
  normalization_shift(aligned_fraction, aligned_exponent);
  denormalization_shift(aligned_fraction, aligned_exponent, spec);
  unbiased_floatt result;
  result.fraction=aligned_fraction;
  result.exponent=aligned_exponent;
  result.sign=src.sign;
  result.NaN=src.NaN;
  result.infinity=src.infinity;
  rounding_mode_bitst rounding_mode_bits(rm);
  round_fraction(result, rounding_mode_bits, spec);
  round_exponent(result, rounding_mode_bits, spec);
  return pack(bias(result, spec), spec);
```
`result.zero` is never read after this point. -/
def rounder (b : RMBits) (src : UFloat) : BV :=
  let eb := max (addressBits sp.f) sp.e + 1
  let ex0 := if src.exponent.w < eb then src.exponent.resize true eb else src.exponent
  let n := normalizationShift src.fraction ex0
  let d := denormalizationShift sp n.1 n.2
  let r : UFloat := { sign := src.sign, infinity := src.infinity, zero := false,
                      NaN := src.NaN, fraction := d.1, exponent := d.2 }
  pack (bias sp (roundExponent sp b (roundFraction sp b r)))

end FloatBv
