/-
Module: Comparisons: `lt_or_le` and `rel`

Models `bv_utilst::lt_or_le`, `unsigned_less_than`, `signed_less_than` and
`rel` (`src/solvers/flattening/bv_utils.cpp`).  `COMPACT_LT_OR_LE` is
defined and `INCLUDE_REDUNDANT_CLAUSES` is not, so the compact encoding is
used when `prop.has_set_to() && prop.cnf_handled_well()`, and the encoding
through `carry_out` otherwise.

The compact encodings allocate *compare-below* variables `cb[i]`, "the bits
above `i` are equal, so bit `i` decides", and a `result` variable.  They
constrain `cb` only in one direction (`cb[i]` and equal bits imply
`cb[i-1]`), so `cb` is not a function of the inputs: the proof of `ext`
chooses its values, and the proof of `sound` does not need them to be
determined.
-/

import Flattening.Impl.Adder

namespace Flattening

variable (P : PropIface)

/-- `vec[i]`, for the vectors of literals the encodings index. -/
def litAt (v : Bv) (i : Nat) : Lit := v.getD i (Lit.const false)

/-- The clauses that give the result at bit `i`:
```cpp
        prop.lcnf(!compareBelow[i], bv0[i], !bv1[i], result);
        prop.lcnf(!compareBelow[i], !bv0[i], bv1[i], !result);
```
-/
def ltResultClauses (cb a b : Bv) (result : Lit) (i : Nat) : List (List Lit) :=
  [ [(litAt cb i).not, litAt a i, (litAt b i).not, result],
    [(litAt cb i).not, (litAt a i).not, litAt b i, result.not] ]

/-- The clauses that chain `cb[i]` to `cb[i-1]`:
```cpp
      for(i = start; i > 0; i--)
      {
        prop.lcnf(!compareBelow[i], !bv0[i], !bv1[i], compareBelow[i - 1]);
        prop.lcnf(!compareBelow[i], bv0[i], bv1[i], compareBelow[i - 1]);
      }
```
-/
def ltChainClauses (cb a b : Bv) : Nat → List (List Lit)
  | 0 => []
  | i + 1 =>
    [(litAt cb (i + 1)).not, (litAt a (i + 1)).not, (litAt b (i + 1)).not, litAt cb i] ::
    [(litAt cb (i + 1)).not, litAt a (i + 1), litAt b (i + 1), litAt cb i] ::
    ltChainClauses cb a b i

/-- The base case:
```cpp
      prop.lcnf(
        !compareBelow[0], !bv0[0], !bv1[0], (or_equal) ? result : !result);
      prop.lcnf(
        !compareBelow[0], bv0[0], bv1[0], (or_equal) ? result : !result);
```
-/
def ltBaseClauses (orEqual : Bool) (cb a b : Bv) (result : Lit) : List (List Lit) :=
  let r := if orEqual then result else result.not
  [ [(litAt cb 0).not, (litAt a 0).not, (litAt b 0).not, r],
    [(litAt cb 0).not, litAt a 0, litAt b 0, r] ]

/-- The result clauses for `i = start` down to `0`, signed case:
```cpp
      size_t i = start;
      do
      {
        if(compareBelow[i].is_false())
          continue;
        ... ltResultClauses ...
      } while(i-- != 0);
```
-/
def ltSignedResultLoop (cb a b : Bv) (result : Lit) : Nat → List (List Lit)
  | 0 => if (litAt cb 0).isFalse then [] else ltResultClauses cb a b result 0
  | i + 1 =>
    (if (litAt cb (i + 1)).isFalse then [] else ltResultClauses cb a b result (i + 1)) ++
      ltSignedResultLoop cb a b result i

/-- The result clauses for `i = start` down to `0`, unsigned case (no
`is_false` test there). -/
def ltUnsignedResultLoop (cb a b : Bv) (result : Lit) : Nat → List (List Lit)
  | 0 => ltResultClauses cb a b result 0
  | i + 1 => ltResultClauses cb a b result (i + 1) ++ ltUnsignedResultLoop cb a b result i

/-- The compact signed comparison, from `INVARIANT(bv0.size() >= 2, ...)`
on:
```cpp
      bvt compareBelow = prop.new_variables(bv0.size() - 1);
      size_t start = compareBelow.size() - 1;

      literalt &firstComp = compareBelow[start];
      if(top0.is_false())
        firstComp = !top1;
      else if(top0.is_true())
        firstComp = top1;
      else if(top1.is_false())
        firstComp = !top0;
      else if(top1.is_true())
        firstComp = top0;

      literalt result = prop.new_variable();

      prop.lcnf(top0, top1, firstComp);  // + + compare needed
      prop.lcnf(top0, !top1, !result); // + - result false and no compare needed
      prop.lcnf(!top0, top1, result); // - + result true and no compare needed
      prop.lcnf(!top0, !top1, firstComp);  // - - negated compare needed
```
then the result loop, the chain and the base case.  `firstComp` is a
reference into `compareBelow`, so the assignments replace
`compareBelow[start]` for all later uses.
-/
def ltSignedCompact (orEqual : Bool) (a b : Bv) (s : P.St) : Lit × P.St :=
  let top0 := signBit a
  let top1 := signBit b
  let cbv := newVariables P (a.length - 1) s
  let start := a.length - 2
  let firstComp :=
    if top0.isFalse then top1.not
    else if top0.isTrue then top1
    else if top1.isFalse then top0.not
    else if top1.isTrue then top0
    else litAt cbv.1 start
  let cb := cbv.1.set start firstComp
  let result := P.newVariable cbv.2
  let cls :=
    [ [top0, top1, firstComp], [top0, top1.not, result.1.not],
      [top0.not, top1, result.1], [top0.not, top1.not, firstComp] ] ++
    ltSignedResultLoop cb a b result.1 start ++
    ltChainClauses cb a b start ++
    ltBaseClauses orEqual cb a b result.1
  (result.1, lcnfs P cls result.2)

/-- The compact unsigned comparison once the scan has found the highest bit
`i` at which `bv0[i]` and `bv1[i]` are not the same literal and not both
constant:
```cpp
            same_prefix = false;
            start = i;
            compareBelow = prop.new_variables(i);
            compareBelow.push_back(const_literal(true));
            result = prop.new_variable();
```
followed by the result clauses for `i` down to `0`, the chain and the base
case. -/
def ltUnsignedFrom (orEqual : Bool) (a b : Bv) (i : Nat) (s : P.St) : Lit × P.St :=
  let cbv := newVariables P i s
  let cb := cbv.1 ++ [Lit.const true]
  let result := P.newVariable cbv.2
  let cls :=
    ltUnsignedResultLoop cb a b result.1 i ++
    ltChainClauses cb a b i ++
    ltBaseClauses orEqual cb a b result.1
  (result.1, lcnfs P cls result.2)

/-- The scan of the compact unsigned comparison, from bit `i` down:
```cpp
      bool same_prefix = true;
      size_t i = start;
      do
      {
        if(same_prefix)
        {
          if(i == 0)
          {
            if(or_equal)
              return prop.lor(!bv0[0], bv1[0]);
            else
              return prop.land(!bv0[0], bv1[0]);
          }
          else if(bv0[i] == bv1[i])
            continue;
          else if(bv0[i].is_false() && bv1[i].is_true())
            return const_literal(true);
          else if(bv0[i].is_true() && bv1[i].is_false())
            return const_literal(false);
          else
          { ... ltUnsignedFrom ... }
        }
        ...
      } while(i-- != 0);
```
-/
def ltUnsignedScan (orEqual : Bool) (a b : Bv) : Nat → P.St → Lit × P.St
  | 0, s =>
    if orEqual then P.lor (litAt a 0).not (litAt b 0) s
    else P.land (litAt a 0).not (litAt b 0) s
  | i + 1, s =>
    if litAt a (i + 1) = litAt b (i + 1) then ltUnsignedScan orEqual a b i s
    else if (litAt a (i + 1)).isFalse && (litAt b (i + 1)).isTrue then (Lit.const true, s)
    else if (litAt a (i + 1)).isTrue && (litAt b (i + 1)).isFalse then (Lit.const false, s)
    else ltUnsignedFrom P orEqual a b (i + 1) s

/-- The encoding of `lt_or_le` without `COMPACT_LT_OR_LE`, before
`or_equal` is applied:
```cpp
    // A <= B  iff  there is an overflow on A-B
    literalt carry=
      carry_out(bv0, inverted(bv1), const_literal(true));
    literalt result;
    if(rep==representationt::SIGNED)
      result = prop.lxor(prop.lequal(sign_bit(bv0), sign_bit(bv1)), carry);
    else
      result = !carry;
```
-/
def ltCarryStrict (a b : Bv) (rep : Rep) (s : P.St) : Lit × P.St :=
  let c := carryOut P a (inverted b) (Lit.const true) s
  match rep with
  | .signed =>
    let e := P.lequal (signBit a) (signBit b) c.2
    P.lxor e.1 c.1 e.2
  | .unsigned => (c.1.not, c.2)

/-- `lt_or_le(or_equal, bv0, bv1, rep)`. -/
def ltOrLe (orEqual : Bool) (a b : Bv) (rep : Rep) (s : P.St) : Lit × P.St :=
  if P.hasSetTo && P.cnfWell then
    match rep with
    | .signed =>
      let top0 := signBit a
      let top1 := signBit b
      if top0.isFalse && top1.isTrue then (Lit.const false, s)
      else if top0.isTrue && top1.isFalse then (Lit.const true, s)
      else if a.length = 1 then
        if orEqual then P.lor top0 top1.not s else P.land top0 top1.not s
      else ltSignedCompact P orEqual a b s
    | .unsigned => ltUnsignedScan P orEqual a b (a.length - 1) s
  else
    let r := ltCarryStrict P a b rep s
    if orEqual then
      -- result=prop.lor(result, equal(bv0, bv1));
      let e := equal P a b r.2
      P.lor r.1 e.1 e.2
    else r

/-- `unsigned_less_than(op0, op1)` -/
def unsignedLessThan (a b : Bv) (s : P.St) : Lit × P.St := ltOrLe P false a b .unsigned s

/-- `signed_less_than(op0, op1)` -/
def signedLessThan (a b : Bv) (s : P.St) : Lit × P.St := ltOrLe P false a b .signed s

/-- The relations `rel` accepts: `ID_equal`, `ID_notequal`, `ID_le`,
`ID_lt`, `ID_ge`, `ID_gt`.  Any other id is `UNREACHABLE`. -/
inductive RelId where
  | equal
  | notequal
  | le
  | lt
  | ge
  | gt
  deriving DecidableEq, Repr

/-- `rel(bv0, id, bv1, rep)`:
```cpp
  if(id==ID_equal)
    return equal(bv0, bv1);
  else if(id==ID_notequal)
    return !equal(bv0, bv1);
  else if(id==ID_le)
    return lt_or_le(true, bv0, bv1, rep);
  else if(id==ID_lt)
    return lt_or_le(false, bv0, bv1, rep);
  else if(id==ID_ge)
    return lt_or_le(true, bv1, bv0, rep); // swapped
  else if(id==ID_gt)
    return lt_or_le(false, bv1, bv0, rep); // swapped
```
-/
def rel (a : Bv) (id : RelId) (b : Bv) (rep : Rep) (s : P.St) : Lit × P.St :=
  match id with
  | .equal => equal P a b s
  | .notequal => let r := equal P a b s; (r.1.not, r.2)
  | .le => ltOrLe P true a b rep s
  | .lt => ltOrLe P false a b rep s
  | .ge => ltOrLe P true b a rep s
  | .gt => ltOrLe P false b a rep s

end Flattening
