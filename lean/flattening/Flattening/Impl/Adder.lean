/-
Module: Adders, incrementers, negation, selection and equality

Models, from `src/solvers/flattening/bv_utils.cpp` (and the inline
functions of `bv_utils.h`): `full_adder`, `carry`, `adder`, `carry_out`,
both `add_sub`s, `adder_no_overflow`, `overflow_add`, `overflow_sub`,
`saturating_add_sub`, `incrementer`, `negate`, `negate_no_overflow`,
`overflow_negate`, `cond_negate`, `cond_negate_no_overflow`,
`absolute_value`, `select`, `set_equal`, `cond_implies_equal`, `equal`,
`is_zero`, `is_not_zero`, `is_int_min`, `is_one`, `is_all_ones`.

Every function takes the `propt` state and returns its result with the new
state; a sequence of calls in the C++ is a chain of `let r := ...` here, in
the same order.  Where C++ leaves the order unspecified (the arguments of a
call that are themselves calls) the model evaluates left to right; no
theorem depends on that order, since every gate is specified by what it
computes and not by which variables it allocates.

`OPTIMAL_FULL_ADDER` and `COMPACT_CARRY` are defined in `bv_utils.cpp`, so
the `#ifdef`ed branches are live; which one runs depends on
`has_set_to() && cnf_handled_well()`, the flag `P.hasSetTo && P.cnfWell`.
-/

import Flattening.Impl.Static

namespace Flattening

variable (P : PropIface)

/-- The constant input of a full adder, as `full_adder` looks for it:
```cpp
    if(a.is_constant())
    { x = b; y = carry_in; constantProp = (a.is_true()) ? 1 : 0; }
    else if(b.is_constant())
    { x = a; y = carry_in; constantProp = (b.is_true()) ? 1 : 0; }
    else if(carry_in.is_constant())
    { x = a; y = b; constantProp = (carry_in.is_true()) ? 1 : 0; }
```
-/
def constInput (a b c : Lit) : Option (Bool × Lit × Lit) :=
  if a.isConst then some (a.isTrue, b, c)
  else if b.isConst then some (b.isTrue, a, c)
  else if c.isConst then some (c.isTrue, a, b)
  else none

/-- The fourteen clauses `full_adder` adds for `carry_out` and `sum`:
```cpp
      prop.lcnf(!a,        !b, carry_out);
      prop.lcnf(!a, !carry_in, carry_out);
      prop.lcnf(!b, !carry_in, carry_out);
      prop.lcnf(a,        b, !carry_out);
      prop.lcnf(a, carry_in, !carry_out);
      prop.lcnf(b, carry_in, !carry_out);
      prop.lcnf(a, !sum, !carry_out);
      prop.lcnf(b, !sum, !carry_out);
      prop.lcnf(carry_in, !sum, !carry_out);
      prop.lcnf(!a, sum, carry_out);
      prop.lcnf(!b, sum, carry_out);
      prop.lcnf(!carry_in, sum, carry_out);
      prop.lcnf(!a, !b, !carry_in,  sum);
      prop.lcnf(a,  b,  carry_in, !sum);
```
-/
def fullAdderClauses (a b c co sum : Lit) : List (List Lit) :=
  [ [a.not, b.not, co], [a.not, c.not, co], [b.not, c.not, co],
    [a, b, co.not], [a, c, co.not], [b, c, co.not],
    [a, sum.not, co.not], [b, sum.not, co.not], [c, sum.not, co.not],
    [a.not, sum, co], [b.not, sum, co], [c.not, sum, co],
    [a.not, b.not, c.not, sum], [a, b, c, sum.not] ]

/-- The six clauses of the `COMPACT_CARRY` encoding:
```cpp
    prop.lcnf(a,  b,     !x);
    prop.lcnf(a, !b,  c, !x);
    prop.lcnf(a, !b, !c,  x);
    prop.lcnf(!a,  b,  c, !x);
    prop.lcnf(!a,  b, !c,  x);
    prop.lcnf(!a, !b,      x);
```
-/
def carryClauses (a b c x : Lit) : List (List Lit) :=
  [ [a, b, x.not], [a, b.not, c, x.not], [a, b.not, c.not, x],
    [a.not, b, c, x.not], [a.not, b, c.not, x], [a.not, b.not, x] ]

/-- `carry(a, b, c)`, the majority of three literals. -/
def carry (a b c : Lit) (s : P.St) : Lit × P.St :=
  if P.hasSetTo && P.cnfWell then
    let constCount := a.isConst.toNat + b.isConst.toNat + c.isConst.toNat
    if 2 ≤ constCount then
      -- prop.lor(prop.lor(prop.land(a, b), prop.land(a, c)), prop.land(b, c))
      let r1 := P.land a b s
      let r2 := P.land a c r1.2
      let r3 := P.lor r1.1 r2.1 r2.2
      let r4 := P.land b c r3.2
      P.lor r3.1 r4.1 r4.2
    else if a = b then (a, s)
    else if a = c then (a, s)
    else if b = c then (b, s)
    else
      let x := P.newVariable s
      (x.1, lcnfs P (carryClauses a b c x.1) x.2)
  else
    -- tmp.push_back(prop.land(a, b)); ... return prop.lor(tmp);
    let r1 := P.land a b s
    let r2 := P.land a c r1.2
    let r3 := P.land b c r2.2
    P.lorL [r1.1, r2.1, r3.1] r3.2

/-- `full_adder(a, b, carry_in, carry_out)`, returning `(sum, carry_out)`.
`carry_in` is passed by value, so the call `full_adder(op0[i], op1[i],
carry_out, carry_out)` in `adder` reads the old carry throughout. -/
def fullAdder (a b c : Lit) (s : P.St) : (Lit × Lit) × P.St :=
  if P.hasSetTo && P.cnfWell then
    match constInput a b c with
    | some (true, x, y) =>
      -- carry_out = prop.lor(x, y); sum = prop.lequal(x, y);
      let co := P.lor x y s
      let sum := P.lequal x y co.2
      ((sum.1, co.1), sum.2)
    | some (false, x, y) =>
      -- carry_out = prop.land(x, y); sum = prop.lxor(x, y);
      let co := P.land x y s
      let sum := P.lxor x y co.2
      ((sum.1, co.1), sum.2)
    | none =>
      let co := P.newVariable s
      let sum := P.newVariable co.2
      ((sum.1, co.1), lcnfs P (fullAdderClauses a b c co.1 sum.1) sum.2)
  else
    -- carry_out=carry(a, b, carry_in);
    -- return prop.lxor(prop.lxor(a, b), carry_in);
    let co := carry P a b c s
    let t := P.lxor a b co.2
    let sum := P.lxor t.1 c t.2
    ((sum.1, co.1), sum.2)

/-- `adder(op0, op1, carry_in)`, returning `(sum, carry_out)`:
```cpp
  std::pair<bvt, literalt> result{bvt{}, carry_in};
  literalt &carry_out = result.second;
  for(std::size_t i = 0; i < op0.size(); i++)
    result.first.push_back(full_adder(op0[i], op1[i], carry_out, carry_out));
```
-/
def adder : Bv → Bv → Lit → P.St → (Bv × Lit) × P.St
  | x :: xs, y :: ys, c, s =>
    let fa := fullAdder P x y c s
    let rest := adder xs ys fa.1.2 fa.2
    ((fa.1.1 :: rest.1.1, rest.1.2), rest.2)
  | _, _, c, s => (([], c), s)

/-- `carry_out(op0, op1, carry_in)`:
```cpp
  literalt carry_out=carry_in;
  for(std::size_t i=0; i<op0.size(); i++)
    carry_out=carry(op0[i], op1[i], carry_out);
```
-/
def carryOut : Bv → Bv → Lit → P.St → Lit × P.St
  | x :: xs, y :: ys, c, s =>
    let r := carry P x y c s
    carryOut xs ys r.1 r.2
  | _, _, c, s => (c, s)

/-- `add_sub(op0, op1, bool subtract)`:
```cpp
  literalt carry_in=const_literal(subtract);
  bvt tmp_op1=subtract?inverted(op1):op1;
  return adder(op0, tmp_op1, carry_in).first;
```
-/
def addSub (a b : Bv) (subtract : Bool) (s : P.St) : Bv × P.St :=
  let r := adder P a (if subtract then inverted b else b) (Lit.const subtract) s
  (r.1.1, r.2)

/-- `add(op0, op1)` -/
def add (a b : Bv) (s : P.St) : Bv × P.St := addSub P a b false s

/-- `sub(op0, op1)` -/
def sub (a b : Bv) (s : P.St) : Bv × P.St := addSub P a b true s

/-- `select(s, a, b)`: bitwise `s ? a : b`. -/
def select (c : Lit) : Bv → Bv → P.St → Bv × P.St
  | x :: xs, y :: ys, s =>
    let r := P.lselect c x y s
    let rest := select c xs ys r.2
    (r.1 :: rest.1, rest.2)
  | _, _, s => ([], s)

/-- `add_sub(op0, op1, literalt subtract)`:
```cpp
  const bvt op1_sign_applied=
    select(subtract, inverted(op1), op1);
  return adder(op0, op1_sign_applied, subtract).first;
```
-/
def addSubLit (a b : Bv) (subtract : Lit) (s : P.St) : Bv × P.St :=
  let r1 := select P subtract (inverted b) b s
  let r2 := adder P a r1.1 subtract r1.2
  (r2.1.1, r2.2)

/-- `overflow_add(op0, op1, rep)`:
```cpp
  if(rep==representationt::SIGNED)
  {
    literalt old_sign = sign_bit(op0);
    literalt sign_the_same = prop.lequal(sign_bit(op0), sign_bit(op1));
    bvt result=add(op0, op1);
    return prop.land(sign_the_same, prop.lxor(sign_bit(result), old_sign));
  }
  else if(rep==representationt::UNSIGNED)
    return carry_out(op0, op1, const_literal(false));
```
-/
def overflowAdd (a b : Bv) (rep : Rep) (s : P.St) : Lit × P.St :=
  match rep with
  | .signed =>
    let same := P.lequal (signBit a) (signBit b) s
    let r := add P a b same.2
    let x := P.lxor (signBit r.1) (signBit a) r.2
    P.land same.1 x.1 x.2
  | .unsigned => carryOut P a b (Lit.const false) s

/-- `incrementer(bv, carry_in, carry_out)`, returning `(bv, carry_out)`:
```cpp
  carry_out=carry_in;
  for(auto &literal : bv)
  {
    literalt new_carry = prop.land(carry_out, literal);
    literal = prop.lxor(literal, carry_out);
    carry_out=new_carry;
  }
```
-/
def incrementer : Bv → Lit → P.St → (Bv × Lit) × P.St
  | [], c, s => (([], c), s)
  | x :: xs, c, s =>
    let nc := P.land c x s
    let l := P.lxor x c nc.2
    let rest := incrementer xs nc.1 l.2
    ((l.1 :: rest.1.1, rest.1.2), rest.2)

/-- `inc(op)`, `incrementer(op, const_literal(true))`. -/
def inc (a : Bv) (s : P.St) : Bv × P.St :=
  let r := incrementer P a (Lit.const true) s
  (r.1.1, r.2)

/-- `negate(bv)`: invert and increment. -/
def negate (a : Bv) (s : P.St) : Bv × P.St :=
  let r := incrementer P (inverted a) (Lit.const true) s
  (r.1.1, r.2)

/-- `is_zero(op)`, `!prop.lor(op)`. -/
def isZero (a : Bv) (s : P.St) : Lit × P.St :=
  let r := P.lorL a s
  (r.1.not, r.2)

/-- `is_not_zero(op)`, `prop.lor(op)`. -/
def isNotZero (a : Bv) (s : P.St) : Lit × P.St := P.lorL a s

/-- `is_all_ones(op)`, `prop.land(op)`. -/
def isAllOnes (a : Bv) (s : P.St) : Lit × P.St := P.landL a s

/-- `is_int_min(op)`: flip the sign bit, then `is_zero`.
```cpp
    bvt tmp=op;
    tmp[tmp.size()-1]=!tmp[tmp.size()-1];
    return is_zero(tmp);
```
-/
def isIntMin (a : Bv) (s : P.St) : Lit × P.St :=
  isZero P (a.dropLast ++ [(signBit a).not]) s

/-- `is_one(bv)`:
```cpp
  tmp=bv;
  tmp.erase(tmp.begin(), tmp.begin()+1);
  return prop.land(is_zero(tmp), bv[0]);
```
-/
def isOne (a : Bv) (s : P.St) : Lit × P.St :=
  let z := isZero P a.tail s
  P.land z.1 (a.headD (Lit.const false)) z.2

/-- `overflow_negate(bv)`:
```cpp
  bvt should_be_zeros(bv);
  should_be_zeros.pop_back();
  return prop.land(sign_bit(bv), !prop.lor(should_be_zeros));
```
-/
def overflowNegate (a : Bv) (s : P.St) : Lit × P.St :=
  let o := P.lorL a.dropLast s
  P.land (signBit a) o.1.not o.2

/-- `overflow_sub(op0, op1, rep)`:
```cpp
  if(rep==representationt::SIGNED)
  {
    literalt op1_is_int_min=is_int_min(op1);
    literalt op0_is_negative = sign_bit(op0);
    return
      prop.lselect(op1_is_int_min,
        !op0_is_negative,
        overflow_add(op0, negate(op1), representationt::SIGNED));
  }
  else if(rep==representationt::UNSIGNED)
    return !carry_out(op0, inverted(op1), const_literal(true));
```
-/
def overflowSub (a b : Bv) (rep : Rep) (s : P.St) : Lit × P.St :=
  match rep with
  | .signed =>
    let m := isIntMin P b s
    let nb := negate P b m.2
    let o := overflowAdd P a nb.1 .signed nb.2
    P.lselect m.1 (signBit a).not o.1 o.2
  | .unsigned =>
    let c := carryOut P a (inverted b) (Lit.const true) s
    (c.1.not, c.2)

/-- `adder_no_overflow(op0, op1, subtract, rep)`:
```cpp
  const bvt tmp_op = subtract ? inverted(op1) : op1;
  if(rep==representationt::SIGNED)
  {
    literalt old_sign = sign_bit(op0);
    literalt sign_the_same = prop.lequal(sign_bit(op0), sign_bit(tmp_op));
    bvt sum = adder(op0, tmp_op, const_literal(subtract)).first;
    prop.l_set_to_false(
      prop.land(sign_the_same, prop.lxor(sign_bit(sum), old_sign)));
    return sum;
  }
  else
  {
    auto result = adder(op0, tmp_op, const_literal(subtract));
    prop.l_set_to(result.second, subtract);
    return std::move(result.first);
  }
```
-/
def adderNoOverflow (a b : Bv) (subtract : Bool) (rep : Rep) (s : P.St) : Bv × P.St :=
  let t := if subtract then inverted b else b
  match rep with
  | .signed =>
    let same := P.lequal (signBit a) (signBit t) s
    let sum := adder P a t (Lit.const subtract) same.2
    let x := P.lxor (signBit sum.1.1) (signBit a) sum.2
    let o := P.land same.1 x.1 x.2
    (sum.1.1, P.lsetTo o.1 false o.2)
  | .unsigned =>
    let r := adder P a t (Lit.const subtract) s
    (r.1.1, P.lsetTo r.1.2 subtract r.2)

/-- `add_sub_no_overflow(op0, op1, subtract, rep)`. -/
def addSubNoOverflow (a b : Bv) (subtract : Bool) (rep : Rep) (s : P.St) : Bv × P.St :=
  adderNoOverflow P a b subtract rep s

/-- `cond_negate(bv, cond)`:
```cpp
  bvt neg_bv=negate(bv);
  for(std::size_t i=0; i<bv.size(); i++)
    result[i]=prop.lselect(cond, neg_bv[i], bv[i]);
```
-/
def condNegate (a : Bv) (c : Lit) (s : P.St) : Bv × P.St :=
  let n := negate P a s
  select P c n.1 a n.2

/-- `absolute_value(bv)`, `cond_negate(bv, sign_bit(bv))`. -/
def absoluteValue (a : Bv) (s : P.St) : Bv × P.St := condNegate P a (signBit a) s

/-- `negate_no_overflow(bv)`:
```cpp
  prop.l_set_to_false(overflow_negate(bv));
  return negate(bv);
```
-/
def negateNoOverflow (a : Bv) (s : P.St) : Bv × P.St :=
  let o := overflowNegate P a s
  negate P a (P.lsetTo o.1 false o.2)

/-- `cond_negate_no_overflow(bv, cond)`:
```cpp
  prop.l_set_to_true(prop.limplies(cond, !overflow_negate(bv)));
  return cond_negate(bv, cond);
```
-/
def condNegateNoOverflow (a : Bv) (c : Lit) (s : P.St) : Bv × P.St :=
  let o := overflowNegate P a s
  let i := P.limplies c o.1.not o.2
  condNegate P a c (P.lsetTo i.1 true i.2)

/-- `set_equal(a, b)`: `prop.set_equal(a[i], b[i])` for each bit. -/
def setEqualBv : Bv → Bv → P.St → P.St
  | x :: xs, y :: ys, s => setEqualBv xs ys (P.setEqual x y s)
  | _, _, s => s

/-- The literals `equal` conjoins: `prop.lequal(op0[i], op1[i])`. -/
def equalBits : Bv → Bv → P.St → Bv × P.St
  | x :: xs, y :: ys, s =>
    let r := P.lequal x y s
    let rest := equalBits xs ys r.2
    (r.1 :: rest.1, rest.2)
  | _, _, s => ([], s)

/-- `equal(op0, op1)` (`COMPACT_EQUAL_CONST` is not defined):
```cpp
  for(std::size_t i=0; i<op0.size(); i++)
    equal_bv[i]=prop.lequal(op0[i], op1[i]);
  return prop.land(equal_bv);
```
-/
def equal (a b : Bv) (s : P.St) : Lit × P.St :=
  let e := equalBits P a b s
  P.landL e.1 e.2

/-- The clauses `cond_implies_equal` adds when `cnf_handled_well()`. -/
def condImpliesEqualClauses (c : Lit) : Bv → Bv → List (List Lit)
  | x :: xs, y :: ys => [c.not, x, y.not] :: [c.not, x.not, y] :: condImpliesEqualClauses c xs ys
  | _, _ => []

/-- `cond_implies_equal(cond, a, b)`:
```cpp
  if(prop.cnf_handled_well())
  {
    for(std::size_t i=0; i<a.size(); i++)
    {
      prop.lcnf(!cond,  a[i], !b[i]);
      prop.lcnf(!cond, !a[i],  b[i]);
    }
  }
  else
  {
    prop.limplies(cond, equal(a, b));
  }
```
The `else` branch computes `cond => a == b` and *discards* the literal:
nothing is constrained.  See finding F2 in `AUDIT.md`.
-/
def condImpliesEqual (c : Lit) (a b : Bv) (s : P.St) : Unit × P.St :=
  if P.cnfWell then
    ((), lcnfs P (condImpliesEqualClauses c a b) s)
  else
    let e := equal P a b s
    ((), (P.limplies c e.1 e.2).2)

/-- `saturating_add_sub(op0, op1, subtract, rep)`, unsigned case:
```cpp
    for(const auto &literal : add_sub_result.first)
    {
      result.push_back(
        subtract ? prop.land(literal, carry_out)
                 : prop.lor(literal, carry_out));
    }
```
-/
def saturateUnsigned (subtract : Bool) (co : Lit) : Bv → P.St → Bv × P.St
  | [], s => ([], s)
  | x :: xs, s =>
    let r := if subtract then P.land x co s else P.lor x co s
    let rest := saturateUnsigned subtract co xs r.2
    (r.1 :: rest.1, rest.2)

/-- The signed case, all bits but the sign bit:
```cpp
    for(std::size_t i = 0; i < add_sub_result.first.size() - 1; ++i)
    {
      const auto &literal = add_sub_result.first[i];
      result.push_back(prop.land(
        prop.lor(overflow_to_max_int, literal), !overflow_to_min_int));
    }
```
-/
def saturateSignedLow (toMax toMin : Lit) : Bv → P.St → Bv × P.St
  | [], s => ([], s)
  | x :: xs, s =>
    let o := P.lor toMax x s
    let r := P.land o.1 toMin.not o.2
    let rest := saturateSignedLow toMax toMin xs r.2
    (r.1 :: rest.1, rest.2)

/-- `saturating_add_sub(op0, op1, subtract, rep)`.
```cpp
  literalt carry_in = const_literal(subtract);
  bvt tmp_op1 = subtract ? inverted(op1) : op1;
  auto add_sub_result = adder(op0, tmp_op1, carry_in);
  literalt carry_out = add_sub_result.second;
  ...
  else
  {
    literalt overflow_to_max_int = prop.land(bvt{
      !sign_bit(op0),
      subtract ? sign_bit(op1) : !sign_bit(op1),
      sign_bit(add_sub_result.first)});
    literalt overflow_to_min_int = prop.land(bvt{
      sign_bit(op0),
      subtract ? !sign_bit(op1) : sign_bit(op1),
      !sign_bit(add_sub_result.first)});
    ... (the loop above)
    result.push_back(prop.land(
      prop.lor(overflow_to_min_int, sign_bit(add_sub_result.first)),
      !overflow_to_max_int));
  }
```
-/
def saturatingAddSub (a b : Bv) (subtract : Bool) (rep : Rep) (s : P.St) : Bv × P.St :=
  let r := adder P a (if subtract then inverted b else b) (Lit.const subtract) s
  let sum := r.1.1
  let co := r.1.2
  match rep with
  | .unsigned => saturateUnsigned P subtract co sum r.2
  | .signed =>
    let sb := if subtract then signBit b else (signBit b).not
    let toMax := P.landL [(signBit a).not, sb, signBit sum] r.2
    let toMin := P.landL [signBit a, sb.not, (signBit sum).not] toMax.2
    let low := saturateSignedLow P toMax.1 toMin.1 sum.dropLast toMin.2
    let o := P.lor toMin.1 (signBit sum) low.2
    let top := P.land o.1 toMax.1.not o.2
    (low.1 ++ [top.1], top.2)

end Flattening
