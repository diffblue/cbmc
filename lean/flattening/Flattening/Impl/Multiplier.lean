/-
Module: Multipliers

Models `unsigned_multiplier`, `unsigned_multiplier_no_overflow`,
`signed_multiplier`, `signed_multiplier_no_overflow`, `multiplier` and
`multiplier_no_overflow` (`src/solvers/flattening/bv_utils.cpp`).

`WALLACE_TREE` and `DADDA_TREE` are not defined, so `wallace_tree` and
`dadda_tree` are dead code and not modelled; the partial products are
summed left to right with `add`.
-/

import Flattening.Impl.Adder

namespace Flattening

variable (P : PropIface)

/-- `std::count(bv.begin(), bv.end(), const_literal(true))` -/
def ones (bv : Bv) : Nat := bv.countP (· = Lit.const true)

/-- `land(op1[idx - bit], op0[bit])` for each `idx` from `bit` to the width:
the literals of a partial product above its zeros. -/
def landEach (x : Lit) : Bv → P.St → Bv × P.St
  | [], s => ([], s)
  | y :: ys, s =>
    let r := P.land y x s
    let rest := landEach x ys r.2
    (r.1 :: rest.1, rest.2)

/-- The partial products of `unsigned_multiplier`:
```cpp
  for(std::size_t bit=0; bit<op0.size(); bit++)
  {
    if(op0[bit] == const_literal(false))
      continue;
    bvt pp = zeros(bit);
    pp.reserve(op0.size());
    for(std::size_t idx = bit; idx < op0.size(); idx++)
      pp.push_back(prop.land(op1[idx - bit], op0[bit]));
    pps.push_back(pp);
  }
```
`partialProducts xs b bit` handles `op0[bit..]`, given as `xs`; the width
is `bit + xs.length`. -/
def partialProducts (b : Bv) : Bv → Nat → P.St → List Bv × P.St
  | [], _, s => ([], s)
  | x :: xs, bit, s =>
    if x = Lit.const false then partialProducts b xs (bit + 1) s
    else
      let pp := landEach P x (b.take (xs.length + 1)) s
      let rest := partialProducts b xs (bit + 1) pp.2
      ((zeros bit ++ pp.1) :: rest.1, rest.2)

/-- The summation:
```cpp
    bvt product = pps.front();
    for(auto it = std::next(pps.begin()); it != pps.end(); ++it)
      product = add(product, *it);
```
-/
def sumProducts : Bv → List Bv → P.St → Bv × P.St
  | acc, [], s => (acc, s)
  | acc, pp :: pps, s =>
    let r := add P acc pp s
    sumProducts r.1 pps r.2

/-- The usual quadratic multiplier, the tail of `unsigned_multiplier`:
```cpp
  if(pps.empty())
    return zeros(op0.size());
  else
  { ... sumProducts ... }
```
-/
def plainMultiplier (a b : Bv) (s : P.St) : Bv × P.St :=
  let pps := partialProducts P b a 0 s
  match pps.1 with
  | [] => (zeros a.length, pps.2)
  | pp :: rest => sumProducts P pp rest pps.2

/-- The measure that the negation trick of `unsigned_multiplier`
decreases: the number of one bits of the constant operand. -/
def mulMeasure (a b : Bv) : Nat := if isConstant b then ones b else ones a

theorem mulMeasure_dec {a b n y : Bv} (hy : isConstant y = false)
    (hlt : ones n + 1 < ones (if isConstant b then b else a)) :
    mulMeasure n y < mulMeasure a b := by
  unfold mulMeasure
  simp only [hy, Bool.false_eq_true, ite_false]
  by_cases hb : isConstant b = true
  · simp only [hb, ite_true] at hlt ⊢; omega
  · simp only [hb, Bool.false_eq_true, ite_false] at hlt ⊢; omega

set_option linter.unusedVariables false in
/-- `unsigned_multiplier(_op0, _op1)`:
```cpp
  bvt op0=_op0, op1=_op1;

  if(is_constant(op1))
    std::swap(op0, op1);

  if(is_constant(op0) && !is_constant(op1))
  {
    const bvt negated_op0 = negate(op0);
    const auto ones = [](const bvt &bv)
    { return std::count(bv.begin(), bv.end(), const_literal(true)); };
    if(ones(negated_op0) + 1 < ones(op0))
      return negate(unsigned_multiplier(negated_op0, op1));
  }
  ... plainMultiplier ...
```
`negate(op0)` is called, and its gates added, whether or not the trick is
used.  Termination is `mulMeasure_dec`. -/
def unsignedMultiplier (a b : Bv) (s : P.St) : Bv × P.St :=
  let x := if isConstant b then b else a
  let y := if isConstant b then a else b
  if hy : isConstant x = true ∧ isConstant y = false then
    let n := negate P x s
    if hlt : ones n.1 + 1 < ones x then
      let r := unsignedMultiplier n.1 y n.2
      negate P r.1 r.2
    else plainMultiplier P x y n.2
  else plainMultiplier P x y s
termination_by mulMeasure a b
decreasing_by exact mulMeasure_dec hy.2 hlt

/-- One step of `unsigned_multiplier_no_overflow`, bit `sum` of `op0`:
```cpp
    if(op0[sum]!=const_literal(false))
    {
      bvt tmpop;
      for(std::size_t idx=0; idx<sum; idx++)
        tmpop.push_back(const_literal(false));
      for(std::size_t idx=sum; idx<product.size(); idx++)
        tmpop.push_back(prop.land(op1[idx-sum], op0[sum]));
      product = adder_no_overflow(product, tmpop);
      for(std::size_t idx=op1.size()-sum; idx<op1.size(); idx++)
        prop.l_set_to_false(prop.land(op1[idx], op0[sum]));
    }
```
-/
def noOverflowShiftedOut (x : Lit) : Bv → P.St → P.St
  | [], s => s
  | y :: ys, s =>
    let r := P.land y x s
    noOverflowShiftedOut x ys (P.lsetTo r.1 false r.2)

/-- The loop of `unsigned_multiplier_no_overflow` from bit `sum` on, `xs`
being `op0[sum..]`. -/
def mulNoOverflowLoop (b : Bv) : Bv → Nat → Bv → P.St → Bv × P.St
  | [], _, product, s => (product, s)
  | x :: xs, sum, product, s =>
    if x ≠ Lit.const false then
      let pp := landEach P x (b.take (xs.length + 1)) s
      let p := adderNoOverflow P product (zeros sum ++ pp.1) false .unsigned pp.2
      let s' := noOverflowShiftedOut P x (b.drop (xs.length + 1)) p.2
      mulNoOverflowLoop b xs (sum + 1) p.1 s'
    else mulNoOverflowLoop b xs (sum + 1) product s

/-- `unsigned_multiplier_no_overflow(op0, op1)`:
```cpp
  bvt _op0=op0, _op1=op1;
  PRECONDITION(_op0.size() == _op1.size());
  if(is_constant(_op1))
    _op0.swap(_op1);
  bvt product;
  product.resize(_op0.size());
  for(std::size_t i=0; i<product.size(); i++)
    product[i]=const_literal(false);
  for(std::size_t sum=0; sum<op0.size(); sum++)
    ... (the step above, on op0 and op1) ...
  return product;
```
The swap only affects `_op0` and `_op1`, and the loop reads `op0` and
`op1`: the swap has no effect (finding F4 in `AUDIT.md`). -/
def unsignedMultiplierNoOverflow (a b : Bv) (s : P.St) : Bv × P.St :=
  mulNoOverflowLoop P b a 0 (zeros a.length) s

/-- `signed_multiplier(op0, op1)`:
```cpp
  if(op0.empty() || op1.empty())
    return bvt();
  literalt sign0 = sign_bit(op0);
  literalt sign1 = sign_bit(op1);
  bvt neg0=cond_negate(op0, sign0);
  bvt neg1=cond_negate(op1, sign1);
  bvt result=unsigned_multiplier(neg0, neg1);
  literalt result_sign=prop.lxor(sign0, sign1);
  return cond_negate(result, result_sign);
```
-/
def signedMultiplier (a b : Bv) (s : P.St) : Bv × P.St :=
  if a = [] ∨ b = [] then ([], s)
  else
    let n0 := condNegate P a (signBit a) s
    let n1 := condNegate P b (signBit b) n0.2
    let r := unsignedMultiplier P n0.1 n1.1 n1.2
    let sg := P.lxor (signBit a) (signBit b) r.2
    condNegate P r.1 sg.1 sg.2

/-- `signed_multiplier_no_overflow(op0, op1)`:
```cpp
  if(op0.empty() || op1.empty())
    return bvt();
  literalt sign0 = sign_bit(op0);
  literalt sign1 = sign_bit(op1);
  bvt neg0=cond_negate_no_overflow(op0, sign0);
  bvt neg1=cond_negate_no_overflow(op1, sign1);
  bvt result=unsigned_multiplier_no_overflow(neg0, neg1);
  prop.l_set_to_false(sign_bit(result));
  literalt result_sign=prop.lxor(sign0, sign1);
  return cond_negate_no_overflow(result, result_sign);
```
-/
def signedMultiplierNoOverflow (a b : Bv) (s : P.St) : Bv × P.St :=
  if a = [] ∨ b = [] then ([], s)
  else
    let n0 := condNegateNoOverflow P a (signBit a) s
    let n1 := condNegateNoOverflow P b (signBit b) n0.2
    let r := unsignedMultiplierNoOverflow P n0.1 n1.1 n1.2
    let s1 := P.lsetTo (signBit r.1) false r.2
    let sg := P.lxor (signBit a) (signBit b) s1
    condNegateNoOverflow P r.1 sg.1 sg.2

/-- `multiplier(op0, op1, rep)` -/
def multiplier (a b : Bv) (rep : Rep) (s : P.St) : Bv × P.St :=
  match rep with
  | .signed => signedMultiplier P a b s
  | .unsigned => unsignedMultiplier P a b s

/-- `multiplier_no_overflow(op0, op1, rep)` -/
def multiplierNoOverflow (a b : Bv) (rep : Rep) (s : P.St) : Bv × P.St :=
  match rep with
  | .signed => signedMultiplierNoOverflow P a b s
  | .unsigned => unsignedMultiplierNoOverflow P a b s

end Flattening
