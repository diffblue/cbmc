/-
Module: `round_to_integral`, `round_up`, `build_constant`

Models `float_utilst::round_to_integral`, `float_utilst::round_up` and
`float_utilst::build_constant(const ieee_float_valuet &)`
(`src/solvers/floatbv/float_utils.cpp`).  The loops of
`round_to_integral` are written as recursions over the literals, creating
the gates in the order of the C++.
-/

import Floatbv.Impl.ToInteger
import Floatbv.Spec.Round

namespace Floatbv

open Flattening

variable (P : PropIface) (sp : FSpec) (mb : ModeBits)

/-- The parts of an `ieee_float_valuet` that `build_constant` reads:
`get_sign()`, `is_NaN()`, `is_infinity()`, `get_exponent()` (unbiased) and
`get_fraction()` (with the hidden bit). -/
structure IeeeConst where
  sign : Bool
  NaN : Bool
  infinity : Bool
  exponent : Int
  fraction : Nat

/-- The unpacked float `build_constant` builds from `src`. -/
def constUnpacked (c : IeeeConst) : UFloat :=
  { sign := Lit.const c.sign, NaN := Lit.const c.NaN, infinity := Lit.const c.infinity,
    exponent := buildConstant c.exponent sp.e,
    fraction := buildConstant (c.fraction : Int) (sp.f + 1) }

/-- `build_constant(src)`:
```cpp
  unbiased_floatt result;

  result.sign=const_literal(src.get_sign());
  result.NaN=const_literal(src.is_NaN());
  result.infinity=const_literal(src.is_infinity());
  result.exponent=bv_utils.build_constant(src.get_exponent(), spec.e);
  result.fraction=bv_utils.build_constant(src.get_fraction(), spec.f+1);

  return pack(bias(result));
```
-/
def buildConstantF (c : IeeeConst) (s : P.St) : Bv × P.St :=
  let b := bias P sp (constUnpacked sp c) s
  pack P sp b.1 b.2

/-- `ieee_floatt one_float{spec, ROUND_TO_ZERO}; one_float.from_integer(1);`:
`align()` (`src/util/ieee_float.cpp`) gives the fraction `2^f` and the
unbiased exponent `0`. -/
def oneConst : IeeeConst :=
  { sign := false, NaN := false, infinity := false, exponent := 0, fraction := 2 ^ sp.f }

/-- `ieee_floatt half_float{spec, ROUND_TO_ZERO}; half_float.build(1, -1);`:
`align()` gives the fraction `2^f` and the exponent `-1`, which is normal
iff `bias ≥ 2`; for `e = 2`, `0.5` is subnormal: the fraction is `2^(f-1)`
and the exponent is `1 - bias = 0`. -/
def halfConst : IeeeConst :=
  if 2 ≤ sp.bias then
    { sign := false, NaN := false, infinity := false, exponent := -1, fraction := 2 ^ sp.f }
  else
    { sign := false, NaN := false, infinity := false, exponent := 0, fraction := 2 ^ (sp.f - 1) }

/-- `round_up(sign, lsb, rbit, sticky)`:
```cpp
  return prop.lselect(rounding_mode_bits.round_to_even,
    prop.land(rbit, prop.lor(lsb, sticky)),
  prop.lselect(rounding_mode_bits.round_to_away, rbit,
  prop.lselect(rounding_mode_bits.round_to_plus_inf,
    prop.land(!sign, prop.lor(rbit, sticky)),
  prop.lselect(rounding_mode_bits.round_to_minus_inf,
    prop.land(sign, prop.lor(rbit, sticky)),
    const_literal(false)))));
```
-/
def roundUpLit (sign lsb rbit sticky : Lit) (s : P.St) : Lit × P.St :=
  let o1 := P.lor lsb sticky s
  let rte := P.land rbit o1.1 o1.2
  let o2 := P.lor rbit sticky rte.2
  let rpi := P.land sign.not o2.1 o2.2
  let o3 := P.lor rbit sticky rpi.2
  let rmi := P.land sign o3.1 o3.2
  let s4 := P.lselect mb.minusInf rmi.1 (Lit.const false) rmi.2
  let s3 := P.lselect mb.plusInf rpi.1 s4.1 s4.2
  let s2 := P.lselect mb.away rbit s3.1 s3.2
  P.lselect mb.even rte.1 s2.1 s2.2

/-- The loop `for(i=width-1; i>0; --i) low_mask[i-1] = prop.lor(unit[i], low_mask[i]);`
on a `low_mask` that starts as all false: bit `j` is the or of the bits of
`unit` above `j`. -/
def lowMaskLoop : Bv → P.St → Bv × P.St
  | [], s => ([], s)
  | [_], s => ([Lit.const false], s)
  | _ :: y :: rest, s =>
    let r := lowMaskLoop (y :: rest) s
    let t := P.lor y (r.1.headD (Lit.const false)) r.2
    (t.1 :: r.1, t.2)

/-- The loop
```cpp
  for(std::size_t i = 0; i < width; ++i)
  {
    lsb_bits.push_back(prop.land(src[i], unit_ge1[i]));
    if(i + 1 < width)
    {
      rbit_bits.push_back(prop.land(src[i], unit_ge1[i + 1]));
      sticky_bits.push_back(prop.land(src[i], low_mask_ge1[i + 1]));
    }
  }
```
returning `lsb_bits`, `rbit_bits`, `sticky_bits`. -/
def bitsLoop : Bv → Bv → Bv → P.St → (Bv × Bv × Bv) × P.St
  | [x], [u], _, s =>
    let a := P.land x u s
    (([a.1], [], []), a.2)
  | x :: x' :: xs, u :: u' :: us, _ :: l' :: ls, s =>
    let a := P.land x u s
    let b := P.land x u' a.2
    let c := P.land x l' b.2
    let r := bitsLoop (x' :: xs) (u' :: us) (l' :: ls) c.2
    ((a.1 :: r.1.1, b.1 :: r.1.2.1, c.1 :: r.1.2.2), r.2)
  | _, _, _, s => (([], [], []), s)

/-- The loop `masked[i] = prop.land(src[i], !low_mask[i]);`. -/
def maskedLoop : Bv → Bv → P.St → Bv × P.St
  | x :: xs, l :: ls, s =>
    let r := P.land x l.not s
    let rest := maskedLoop xs ls r.2
    (r.1 :: rest.1, rest.2)
  | _, _, s => ([], s)

/-- The part of `round_to_integral` after `abs_lt_1` is known (the rest of
the function above, from `const bvt drop`), for the literals and vectors the
earlier part computed. -/
def roundToIntegralMain (src : Bv) (special expGeF : Lit) (exponent one half : Bv)
    (absLt1 : Lit) (s : P.St) : Bv × P.St :=
  let width := sp.width
  let sign := fSignBit src
  let expW := max sp.e (addressBits sp.f) + 2
  let magnitude := src.dropLast ++ [Lit.const false]
  let dr := sub P (buildConstant sp.f expW) exponent s
  let drop := zeroExt dr.1 width
  let unitGe1 := shiftBv P (buildConstant 1 width) .left drop dr.2
  let lowMaskGe1 := lowMaskLoop P unitGe1.1 unitGe1.2
  let bl := bitsLoop P src unitGe1.1 lowMaskGe1.1 lowMaskGe1.2
  let rbitLt1 := unsignedLessThan P magnitude half bl.2
  let stickyLt1 := equal P magnitude half rbitLt1.2
  let magnitudeMask := List.replicate (width - 1) (Lit.const true) ++ [Lit.const false]
  let lowMask := select P absLt1 magnitudeMask lowMaskGe1.1 stickyLt1.2
  let unit := select P absLt1 one unitGe1.1 lowMask.2
  let lsbOr := P.lorL bl.1.1 unit.2
  let lsb := P.land absLt1.not lsbOr.1 lsbOr.2
  let rbitOr := P.lorL bl.1.2.1 lsb.2
  let rbit := P.lselect absLt1 (rbitLt1.1.not) rbitOr.1 rbitOr.2
  let stickyOr := P.lorL bl.1.2.2 rbit.2
  let sticky := P.lselect absLt1 (stickyLt1.1.not) stickyOr.1 stickyOr.2
  let inc := roundUpLit P mb sign lsb.1 rbit.1 sticky.1 sticky.2
  let masked := maskedLoop P src lowMask.1 inc.2
  let sum := add P masked.1 unit.1 masked.2
  let result := select P inc.1 sum.1 masked.1 sum.2
  let out := P.lor special expGeF result.2
  select P out.1 src result.1 out.2

/-- `round_to_integral(src)`:
```cpp
  PRECONDITION(src.size() == spec.width());
  const std::size_t width = spec.width();
  const literalt sign = sign_bit(src);

  const literalt is_special =
    prop.lor({is_zero(src), is_NaN(src), is_infinity(src)});

  const std::size_t exp_width = std::max(spec.e, address_bits(spec.f)) + 2;
  const bvt biased_exp = get_exponent(src);
  const bvt exponent = bv_utils.sub(
    bv_utils.select(
      bv_utils.is_zero(biased_exp),
      bv_utils.build_constant(1, exp_width),
      bv_utils.zero_extension(biased_exp, exp_width)),
    bv_utils.build_constant(spec.bias(), exp_width));
  const literalt exp_ge_f = !bv_utils.signed_less_than(
    exponent, bv_utils.build_constant(spec.f, exp_width));

  // magnitudes of non-NaN values order like their unsigned encodings
  bvt magnitude = src;
  magnitude.back() = const_literal(false);
  ieee_floatt one_float{spec, ieee_floatt::ROUND_TO_ZERO};
  one_float.from_integer(1);
  ieee_floatt half_float{spec, ieee_floatt::ROUND_TO_ZERO};
  half_float.build(1, -1);
  const bvt one_packed = build_constant(one_float);
  const bvt half_packed = build_constant(half_float);
  const literalt abs_lt_1 = bv_utils.unsigned_less_than(magnitude, one_packed);

  const bvt drop = bv_utils.zero_extension(
    bv_utils.sub(bv_utils.build_constant(spec.f, exp_width), exponent), width);
  const bvt unit_ge1 = bv_utils.shift(
    bv_utils.build_constant(1, width), bv_utilst::shiftt::SHIFT_LEFT, drop);
  // low_mask_ge1 = unit_ge1 - 1, i.e., the bits below the one set bit
  bvt low_mask_ge1(width, const_literal(false));
  for(std::size_t i = width - 1; i > 0; --i)
    low_mask_ge1[i - 1] = prop.lor(unit_ge1[i], low_mask_ge1[i]);
  bvt lsb_bits, rbit_bits, sticky_bits;
  ... (`bitsLoop`)

  // |x| < 1: the unit is 1
  const literalt rbit_lt1 =
    !bv_utils.unsigned_less_than(magnitude, half_packed);
  const literalt sticky_lt1 = !bv_utils.equal(magnitude, half_packed);

  bvt magnitude_mask(width, const_literal(true));
  magnitude_mask.back() = const_literal(false);
  const bvt low_mask = bv_utils.select(abs_lt_1, magnitude_mask, low_mask_ge1);
  const bvt unit = bv_utils.select(abs_lt_1, one_packed, unit_ge1);
  const literalt inc = round_up(
    sign,
    prop.land(!abs_lt_1, prop.lor(lsb_bits)),
    prop.lselect(abs_lt_1, rbit_lt1, prop.lor(rbit_bits)),
    prop.lselect(abs_lt_1, sticky_lt1, prop.lor(sticky_bits)));

  bvt masked(width);
  for(std::size_t i = 0; i < width; ++i)
    masked[i] = prop.land(src[i], !low_mask[i]);
  const bvt result = bv_utils.select(inc, bv_utils.add(masked, unit), masked);

  return bv_utils.select(prop.lor(is_special, exp_ge_f), src, result);
```
Where the C++ leaves the order of evaluation of the arguments of a call
unspecified, the model evaluates left to right. -/
def roundToIntegral (src : Bv) (s : P.St) : Bv × P.St :=
  let z := fIsZero P src s
  let n := fIsNaN P sp src z.2
  let i := fIsInfinity P sp src n.2
  let special := P.lorL [z.1, n.1, i.1] i.2
  let expW := max sp.e (addressBits sp.f) + 2
  let biasedExp := getExponent sp src
  let den := isZero P biasedExp special.2
  let sel := select P den.1 (buildConstant 1 expW) (zeroExt biasedExp expW) den.2
  let exponent := sub P sel.1 (buildConstant sp.bias expW) sel.2
  let lt := signedLessThan P exponent.1 (buildConstant sp.f expW) exponent.2
  let expGeF := lt.1.not
  let magnitude := src.dropLast ++ [Lit.const false]
  let one := buildConstantF P sp (oneConst sp) lt.2
  let half := buildConstantF P sp (halfConst sp) one.2
  let absLt1 := unsignedLessThan P magnitude one.1 half.2
  roundToIntegralMain P sp mb src special.1 expGeF exponent.1 one.1 half.1 absLt1.1 absLt1.2

end Floatbv
