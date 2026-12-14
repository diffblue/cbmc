/-
Module: Dividers

Models `unsigned_divider`, `signed_divider` and `divider`
(`src/solvers/flattening/bv_utils.cpp`).  The power-of-two special case of
`unsigned_divider` is in `#if 0` and not modelled.
-/

import Flattening.Impl.Compare
import Flattening.Impl.Multiplier

namespace Flattening

variable (P : PropIface)

/-- The constraints `unsigned_divider(op0, op1, res, rem)` puts on the fresh
`res` and `rem`, the part after `prop.new_variables`; see `unsignedDivider`
for the C++:
```cpp
  if(is_constant(op0) && is_constant(op1))
  {
    const mp_integer n1 = from_constant(op1);
    if(n1 != 0)
    {
      const mp_integer n0 = from_constant(op0);
      res = build_constant(n0 / n1, width);
      rem = build_constant(n0 % n1, width);
      return;
    }
  }

  literalt is_not_zero=prop.lor(op1);
  res = prop.new_variables(width);
  rem = prop.new_variables(width);
  bvt product=
    unsigned_multiplier_no_overflow(res, op1);
  bvt sum = adder_no_overflow(product, rem);
  literalt is_equal=equal(sum, op0);
  prop.l_set_to_true(prop.limplies(is_not_zero, is_equal));
  prop.l_set_to_true(
    prop.limplies(
      is_not_zero, lt_or_le(false, rem, op1, representationt::UNSIGNED)));
  prop.l_set_to_true(
    prop.limplies(
      is_not_zero, lt_or_le(true, res, op0, representationt::UNSIGNED)));
```
-/
def dividerConstraints (a b res rem : Bv) (nz : Lit) (s : P.St) : P.St :=
  let product := unsignedMultiplierNoOverflow P res b s
  let sum := adderNoOverflow P product.1 rem false .unsigned product.2
  let eq := equal P sum.1 a sum.2
  let i1 := P.limplies nz eq.1 eq.2
  let s1 := P.lsetTo i1.1 true i1.2
  let lt := ltOrLe P false rem b .unsigned s1
  let i2 := P.limplies nz lt.1 lt.2
  let s2 := P.lsetTo i2.1 true i2.2
  let le := ltOrLe P true res a .unsigned s2
  let i3 := P.limplies nz le.1 le.2
  P.lsetTo i3.1 true i3.2

/-- `unsigned_divider`; the constraints on the fresh `res` and `rem` are
`dividerConstraints`. -/
def unsignedDivider (a b : Bv) (s : P.St) : (Bv × Bv) × P.St :=
  let width := a.length
  if isConstant a && isConstant b && fromConstant b ≠ 0 then
    ((buildConstant (fromConstant a / fromConstant b : Nat) width,
      buildConstant (fromConstant a % fromConstant b : Nat) width), s)
  else
    let nz := P.lorL b s
    let res := newVariables P width nz.2
    let rem := newVariables P width res.2
    ((res.1, rem.1), dividerConstraints P a b res.1 rem.1 nz.1 rem.2)

/-- `signed_divider(op0, op1, res, rem)`:
```cpp
  if(op0.empty() || op1.empty())
    return;
  bvt _op0(op0), _op1(op1);
  literalt sign_0 = sign_bit(_op0);
  literalt sign_1 = sign_bit(_op1);
  bvt neg_0=negate(_op0), neg_1=negate(_op1);
  for(std::size_t i=0; i<_op0.size(); i++)
    _op0[i]=(prop.lselect(sign_0, neg_0[i], _op0[i]));
  for(std::size_t i=0; i<_op1.size(); i++)
    _op1[i]=(prop.lselect(sign_1, neg_1[i], _op1[i]));
  unsigned_divider(_op0, _op1, res, rem);
  bvt neg_res=negate(res), neg_rem=negate(rem);
  literalt result_sign=prop.lxor(sign_0, sign_1);
  for(std::size_t i=0; i<res.size(); i++)
    res[i]=prop.lselect(result_sign, neg_res[i], res[i]);
  for(std::size_t i=0; i<res.size(); i++)
    rem[i]=prop.lselect(sign_0, neg_rem[i], rem[i]);
```
For empty operands `res` and `rem` are left as the caller passed them; the
callers in this directory pass empty vectors. -/
def signedDivider (a b : Bv) (s : P.St) : (Bv × Bv) × P.St :=
  if a = [] ∨ b = [] then (([], []), s)
  else
    let s0 := signBit a
    let s1 := signBit b
    let n0 := negate P a s
    let n1 := negate P b n0.2
    let a' := select P s0 n0.1 a n1.2
    let b' := select P s1 n1.1 b a'.2
    let d := unsignedDivider P a'.1 b'.1 b'.2
    let nres := negate P d.1.1 d.2
    let nrem := negate P d.1.2 nres.2
    let sg := P.lxor s0 s1 nrem.2
    let res := select P sg.1 nres.1 d.1.1 sg.2
    let rem := select P s0 nrem.1 d.1.2 res.2
    ((res.1, rem.1), rem.2)

/-- `divider(op0, op1, res, rem, rep)`, with `PRECONDITION(prop.has_set_to())`. -/
def divider (a b : Bv) (rep : Rep) (s : P.St) : (Bv × Bv) × P.St :=
  match rep with
  | .signed => signedDivider P a b s
  | .unsigned => unsignedDivider P a b s

end Flattening
