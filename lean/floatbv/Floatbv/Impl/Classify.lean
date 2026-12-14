/-
Module: Field extraction, classification, `negate`, `abs` and `relation`

Models, from `src/solvers/floatbv/float_utils.cpp`: `get_exponent`,
`get_fraction`, `exponent_all_ones`, `exponent_all_zeros`,
`fraction_all_zeros`, `is_normal`, `is_zero`, `is_infinity`,
`is_plus_inf`, `is_minus_inf`, `is_NaN`, `negate`, `abs` and `relation`,
on top of the model of `bv_utilst` in `lean/flattening`.

`spec` is a field of `float_utilst`; the model passes it as `sp`.  Where
C++ leaves the evaluation order of call arguments unspecified (e.g.
`prop.land(!exponent_all_zeros(src), !exponent_all_ones(src))`), the model
evaluates left to right; no theorem depends on the order.
-/

import Floatbv.Spec.Format

namespace Floatbv

open Flattening

variable (P : PropIface) (sp : FSpec)

/-- `sign_bit(src)`, `src[src.size()-1]`. -/
def fSignBit (src : Bv) : Lit := signBit src

/-- `get_exponent(src)`, `bv_utils.extract(src, spec.f, spec.f+spec.e-1)`. -/
def getExponent (src : Bv) : Bv := extract src sp.f (sp.f + sp.e - 1)

/-- `get_fraction(src)`, `bv_utils.extract(src, 0, spec.f-1)`. -/
def getFraction (src : Bv) : Bv := extract src 0 (sp.f - 1)

/-- The exponent field as `exponent_all_ones` and `exponent_all_zeros`
compute it:
```cpp
  bvt exponent=src;
  exponent.erase(exponent.begin(), exponent.begin()+spec.f);
  exponent.resize(spec.e);
```
-/
def expBits (src : Bv) : Bv := (src.drop sp.f).take sp.e

/-- `exponent_all_ones(src)` -/
def exponentAllOnes (src : Bv) (s : P.St) : Lit × P.St := isAllOnes P (expBits sp src) s

/-- `exponent_all_zeros(src)` -/
def exponentAllZeros (src : Bv) (s : P.St) : Lit × P.St := isZero P (expBits sp src) s

/-- `fraction_all_zeros(src)`: `tmp.resize(spec.f); return is_zero(tmp);` -/
def fractionAllZeros (src : Bv) (s : P.St) : Lit × P.St := isZero P (src.take sp.f) s

/-- `is_normal(src)`:
`prop.land(!exponent_all_zeros(src), !exponent_all_ones(src))`. -/
def fIsNormal (src : Bv) (s : P.St) : Lit × P.St :=
  let z := exponentAllZeros P sp src s
  let o := exponentAllOnes P sp src z.2
  P.land z.1.not o.1.not o.2

/-- `is_zero(src)`: all bits but the sign are zero. -/
def fIsZero (src : Bv) (s : P.St) : Lit × P.St := isZero P src.dropLast s

/-- `is_infinity(src)`:
`prop.land(exponent_all_ones(src), fraction_all_zeros(src))`. -/
def fIsInfinity (src : Bv) (s : P.St) : Lit × P.St :=
  let o := exponentAllOnes P sp src s
  let z := fractionAllZeros P sp src o.2
  P.land o.1 z.1 z.2

/-- `is_plus_inf(src)` and `is_minus_inf(src)`:
```cpp
  and_bv.push_back(!sign_bit(src));   // sign_bit(src) for is_minus_inf
  and_bv.push_back(exponent_all_ones(src));
  and_bv.push_back(fraction_all_zeros(src));
  return prop.land(and_bv);
```
-/
def fIsSignedInf (neg : Bool) (src : Bv) (s : P.St) : Lit × P.St :=
  let sg := if neg then fSignBit src else (fSignBit src).not
  let o := exponentAllOnes P sp src s
  let z := fractionAllZeros P sp src o.2
  P.landL [sg, o.1, z.1] z.2

/-- `is_NaN(src)`:
`prop.land(exponent_all_ones(src), !fraction_all_zeros(src))`. -/
def fIsNaN (src : Bv) (s : P.St) : Lit × P.St :=
  let o := exponentAllOnes P sp src s
  let z := fractionAllZeros P sp src o.2
  P.land o.1 z.1.not z.2

/-- `negate(src)`: flip the sign bit. -/
def fNegate (src : Bv) : Bv := src.dropLast ++ [(fSignBit src).not]

/-- `abs(src)`: clear the sign bit. -/
def fAbs (src : Bv) : Bv := src.dropLast ++ [Lit.const false]

/-- `relation(src1, rel, src2)` for `LT`, `LE` and `EQ`:
```cpp
  literalt is_zero1=is_zero(src1);
  literalt is_zero2=is_zero(src2);
  literalt both_zero=prop.land(is_zero1, is_zero2);
  literalt is_NaN1=is_NaN(src1);
  literalt is_NaN2=is_NaN(src2);
  literalt NaN=prop.lor(is_NaN1, is_NaN2);
  if(rel==relt::LT || rel==relt::LE)
  {
    literalt bitwise_equal=bv_utils.equal(src1, src2);
    literalt signs_different=
      prop.lxor(sign_bit(src1), sign_bit(src2));
    literalt less_than1=bv_utils.unsigned_less_than(src1, src2);
    literalt less_than2=
        prop.lxor(less_than1, prop.land(sign_bit(src1), sign_bit(src2)));
    literalt less_than3=
      prop.lselect(signs_different,
        sign_bit(src1),
        less_than2);
    if(rel==relt::LT)
    {
      and_bv.push_back(less_than3);
      and_bv.push_back(!bitwise_equal);
      and_bv.push_back(!both_zero);
      and_bv.push_back(!NaN);
      return prop.land(and_bv);
    }
    else if(rel==relt::LE)
    {
      or_bv.push_back(less_than3);
      or_bv.push_back(both_zero);
      or_bv.push_back(bitwise_equal);
      return prop.land(prop.lor(or_bv), !NaN);
    }
  }
  else if(rel==relt::EQ)
  {
    literalt bitwise_equal=bv_utils.equal(src1, src2);
    return prop.land(
      prop.lor(bitwise_equal, both_zero),
      !NaN);
  }
```
-/
def relationBase (a : Bv) (r : Relt) (b : Bv) (s : P.St) : Lit × P.St :=
  let z1 := fIsZero P a s
  let z2 := fIsZero P b z1.2
  let bz := P.land z1.1 z2.1 z2.2
  let n1 := fIsNaN P sp a bz.2
  let n2 := fIsNaN P sp b n1.2
  let nan := P.lor n1.1 n2.1 n2.2
  match r with
  | .eq =>
    let be := equal P a b nan.2
    let o := P.lor be.1 bz.1 be.2
    P.land o.1 nan.1.not o.2
  | _ =>
    let be := equal P a b nan.2
    let sd := P.lxor (fSignBit a) (fSignBit b) be.2
    let lt1 := unsignedLessThan P a b sd.2
    let ss := P.land (fSignBit a) (fSignBit b) lt1.2
    let lt2 := P.lxor lt1.1 ss.1 ss.2
    let lt3 := P.lselect sd.1 (fSignBit a) lt2.1 lt2.2
    if r = .lt then
      P.landL [lt3.1, be.1.not, bz.1.not, nan.1.not] lt3.2
    else
      let o := P.lorL [lt3.1, bz.1, be.1] lt3.2
      P.land o.1 nan.1.not o.2

/-- `relation(src1, rel, src2)`: `GT` and `GE` swap the operands. -/
def relation (a : Bv) (r : Relt) (b : Bv) (s : P.St) : Lit × P.St :=
  match r with
  | .gt => relationBase P sp b .lt a s
  | .ge => relationBase P sp b .le a s
  | r => relationBase P sp a r b s

end Floatbv
