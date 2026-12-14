/-
Module: Unpacked floats: `unpack`, `bias`, `pack`, `add_bias`, `sub_bias`

Models `float_utilst::unbiased_floatt`/`biased_floatt` (`float_utils.h`)
and `unpack`, `bias`, `pack`, `add_bias`, `sub_bias`, `build_constant`
(`src/solvers/floatbv/float_utils.cpp`).
-/

import Floatbv.Impl.Classify

namespace Floatbv

open Flattening

variable (P : PropIface) (sp : FSpec)

/-- `unpacked_floatt`.  The unbiased form has an explicit hidden bit and an
unbiased, signed exponent; the biased form an implicit hidden bit and a
biased exponent.  The default constructor sets all flags to
`const_literal(false)`. -/
structure UFloat where
  sign : Lit := Lit.const false
  infinity : Lit := Lit.const false
  zero : Lit := Lit.const false
  NaN : Lit := Lit.const false
  fraction : Bv := []
  exponent : Bv := []

instance : HasBelow UFloat where
  below := fun n u => u.sign.Below n ∧ u.infinity.Below n ∧ u.zero.Below n ∧ u.NaN.Below n ∧
    HasBelow.below n u.fraction ∧ HasBelow.below n u.exponent
  mono := fun h hu => ⟨hu.1.mono h, hu.2.1.mono h, hu.2.2.1.mono h, hu.2.2.2.1.mono h,
    HasBelow.mono h hu.2.2.2.2.1, HasBelow.mono h hu.2.2.2.2.2⟩

/-- `bv_utils.sign_extension(bv, n)` -/
def signExt (bv : Bv) (n : Nat) : Bv := extension bv n .signed

/-- `bv_utils.zero_extension(bv, n)` -/
def zeroExt (bv : Bv) (n : Nat) : Bv := extension bv n .unsigned

/-- `add_bias(src)`: `bv_utils.add(src, bv_utils.build_constant(spec.bias(), spec.e))`. -/
def addBias (src : Bv) (s : P.St) : Bv × P.St := add P src (buildConstant sp.bias sp.e) s

/-- `sub_bias(src)` -/
def subBias (src : Bv) (s : P.St) : Bv × P.St := sub P src (buildConstant sp.bias sp.e) s

/-- `unpack(src)`:
```cpp
  result.sign=sign_bit(src);
  result.fraction=get_fraction(src);
  result.fraction.push_back(is_normal(src)); // add hidden bit
  result.exponent=get_exponent(src);
  literalt denormal=bv_utils.is_zero(result.exponent);
  result.exponent=
    bv_utils.select(denormal,
      bv_utils.build_constant(-spec.bias()+1, spec.e),
      sub_bias(result.exponent));
  result.infinity=is_infinity(src);
  result.zero=is_zero(src);
  result.NaN=is_NaN(src);
```
-/
def unpack (src : Bv) (s : P.St) : UFloat × P.St :=
  let hidden := fIsNormal P sp src s
  let expo := getExponent sp src
  let den := isZero P expo hidden.2
  let sb := subBias P sp expo den.2
  let ex := select P den.1 (buildConstant (1 - (sp.bias : Int)) sp.e) sb.1 sb.2
  let inf := fIsInfinity P sp src ex.2
  let z := fIsZero P src inf.2
  let n := fIsNaN P sp src z.2
  ({ sign := fSignBit src, infinity := inf.1, zero := z.1, NaN := n.1,
     fraction := getFraction sp src ++ [hidden.1], exponent := ex.1 }, n.2)

/-- `exponent[i] = prop.land(exponent[i], !denormal)` for each bit. -/
def landAll (c : Lit) : Bv → P.St → Bv × P.St
  | [], s => ([], s)
  | x :: xs, s =>
    let r := P.land x c s
    let rest := landAll c xs r.2
    (r.1 :: rest.1, rest.2)

/-- `bias(src)`:
```cpp
  result.sign=src.sign;
  result.NaN=src.NaN;
  result.infinity=src.infinity;
  result.exponent=add_bias(src.exponent);
  literalt hidden_bit=src.fraction[src.fraction.size()-1];
  literalt denormal=!hidden_bit;
  result.fraction=src.fraction;
  result.fraction.resize(spec.f);
  for(std::size_t i=0; i<result.exponent.size(); i++)
    result.exponent[i]=
      prop.land(result.exponent[i], !denormal);
```
-/
def bias (u : UFloat) (s : P.St) : UFloat × P.St :=
  let ex := addBias P sp u.exponent s
  let denormal := (signBit u.fraction).not
  let ex' := landAll P denormal.not ex.1 ex.2
  ({ sign := u.sign, NaN := u.NaN, infinity := u.infinity,
     fraction := u.fraction.take sp.f, exponent := ex'.1 }, ex'.2)

/-- `result[i]=prop.lor(src.exponent[i], infinity_or_NaN)` for each bit. -/
def lorAll (c : Lit) : Bv → P.St → Bv × P.St
  | [], s => ([], s)
  | x :: xs, s =>
    let r := P.lor x c s
    let rest := lorAll c xs r.2
    (r.1 :: rest.1, rest.2)

/-- `pack(src)`:
```cpp
  result[result.size()-1]=
    prop.lselect(src.NaN, const_literal(false), src.sign);
  literalt infinity_or_NaN=
    prop.lor(src.NaN, src.infinity);
  for(std::size_t i=0; i<spec.f; i++)
    result[i]=prop.land(src.fraction[i], !infinity_or_NaN);
  result[0]=prop.lor(result[0], src.NaN);
  for(std::size_t i=0; i<spec.e; i++)
    result[i+spec.f]=prop.lor(
      src.exponent[i],
      infinity_or_NaN);
```
The model returns fraction, exponent and sign bits concatenated, lowest
first, as `result` holds them. -/
def pack (u : UFloat) (s : P.St) : Bv × P.St :=
  let sg := P.lselect u.NaN (Lit.const false) u.sign s
  let ion := P.lor u.NaN u.infinity sg.2
  let fr := landAll P ion.1.not (u.fraction.take sp.f) ion.2
  let f0 := P.lor (fr.1.headD (Lit.const false)) u.NaN fr.2
  let ex := lorAll P ion.1 (u.exponent.take sp.e) f0.2
  (f0.1 :: fr.1.tail ++ ex.1 ++ [sg.1], ex.2)

end Floatbv
