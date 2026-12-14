/-
Module: Classification, `abs`, negation, `is_equal` and `relation`

Models the functions of `float_bvt` (`src/solvers/floatbv/float_bv.cpp`)
that build the classification predicates, `abs`, `-`, `==` and the
orderings of floating-point operands, as functions from the values of the
operands to the value of the expression built.  The operators are those of
`Spec/ExprSem.lean`.  A `floatbv` operand is a `BV` of width `spec.width()`
(its pattern; `typecast_exprt(src, bv_typet)` and `typecast_exprt(.,
floatbv)` do not change the pattern).
-/

import FloatBv.Spec.ExprSem

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

/-- `integer2bvrep(2^(width-1) - 1, width)`, the mask of everything but the
sign bit. -/
def magMask (w : Nat) : BV := BV.ofNat w (2 ^ (w - 1) - 1)

/-- `float_bvt::sign_bit`:
```cpp
  const bitvector_typet &bv_type=to_bitvector_type(op.type());
  std::size_t width=bv_type.get_width();
  return extractbit_exprt(op, width-1);
```
-/
def signBit (op : BV) : Bool := op.extractbit (op.w - 1)

/-- `float_bvt::get_exponent`: `extractbits_exprt(src, spec.f, unsignedbv_typet(spec.e))` -/
def getExponent (src : BV) : BV := src.extractbits sp.f sp.e

/-- `float_bvt::get_fraction`: `extractbits_exprt(src, 0, unsignedbv_typet(spec.f))` -/
def getFraction (src : BV) : BV := src.extractbits 0 sp.f

/-- `float_bvt::abs`: `bitand_exprt(op, mask)`, `mask = 2^(width-1) - 1`. -/
def abs (op : BV) : BV := op.band (magMask op.w)

/-- `float_bvt::negation`: `bitxor_exprt(op, 2^(width-1))`. -/
def negation (op : BV) : BV := op.bxor (BV.ofNat op.w (2 ^ (op.w - 1)))

/-- `float_bvt::is_zero`:
```cpp
  const mp_integer v = power(2, width - 1) - 1;
  constant_exprt mask(integer2bvrep(v, width), src.type());
  ieee_float_valuet z(type);
  z.make_zero();
  return equal_exprt(bitand_exprt(src, mask), z.to_expr());
```
-/
def isZero (src : BV) : Bool := decide (src.band (magMask src.w) = ⟨src.w, 0⟩)

/-- `float_bvt::exponent_all_ones`: the exponent equals
`unsignedbv_typet::largest_expr()`. -/
def exponentAllOnes (src : BV) : Bool :=
  decide (getExponent sp src = ⟨sp.e, 2 ^ sp.e - 1⟩)

/-- `float_bvt::exponent_all_zeros` -/
def exponentAllZeros (src : BV) : Bool := decide (getExponent sp src = ⟨sp.e, 0⟩)

/-- `float_bvt::fraction_all_zeros` -/
def fractionAllZeros (src : BV) : Bool := decide (getFraction sp src = ⟨sp.f, 0⟩)

/-- `float_bvt::isinf`: `and_exprt(exponent_all_ones, fraction_all_zeros)` -/
def isinf (src : BV) : Bool := exponentAllOnes sp src && fractionAllZeros sp src

/-- `float_bvt::isnan`: `and_exprt(exponent_all_ones, not_exprt(fraction_all_zeros))` -/
def isnan (src : BV) : Bool := exponentAllOnes sp src && !fractionAllZeros sp src

/-- `float_bvt::isfinite`: `not_exprt(or_exprt(isinf, isnan))` -/
def isfinite (src : BV) : Bool := !(isinf sp src || isnan sp src)

/-- `float_bvt::isnormal`:
`and_exprt(not_exprt(exponent_all_zeros), not_exprt(exponent_all_ones))` -/
def isnormal (src : BV) : Bool :=
  !exponentAllZeros sp src && !exponentAllOnes sp src

/-- `float_bvt::is_equal`:
```cpp
  const and_exprt both_zero(is_zero0, is_zero1);
  const or_exprt nan(isnan0, isnan1);
  const equal_exprt bitwise_equal(src0, src1);
  return and_exprt(or_exprt(bitwise_equal, both_zero), not_exprt(nan));
```
-/
def isEqual (src0 src1 : BV) : Bool :=
  (decide (src0 = src1) || (isZero src0 && isZero src1)) &&
    !(isnan sp src0 || isnan sp src1)

/-- `rounding_mode_bitst`, the five comparisons `rm == k`. -/
structure RMBits where
  even : Bool
  plusInf : Bool
  minusInf : Bool
  zero : Bool
  away : Bool

/-- The values `ieee_floatt::rounding_modet` takes: `ROUND_TO_EVEN = 0`,
`ROUND_TO_MINUS_INF = 1`, `ROUND_TO_PLUS_INF = 2`, `ROUND_TO_ZERO = 3`,
`ROUND_TO_AWAY = 4`. -/
def rmCode : RM → Nat
  | .even => 0
  | .minusInf => 1
  | .plusInf => 2
  | .zero => 3
  | .away => 4

/-- `rounding_mode_bitst::get(rm)`: `round_to_X = equal_exprt(rm,
from_integer(ieee_floatt::ROUND_TO_X, rm.type()))`. -/
def RMBits.get (rm : BV) : RMBits where
  even := decide (rm = BV.ofNat rm.w 0)
  plusInf := decide (rm = BV.ofNat rm.w 2)
  minusInf := decide (rm = BV.ofNat rm.w 1)
  zero := decide (rm = BV.ofNat rm.w 3)
  away := decide (rm = BV.ofNat rm.w 4)

/-- `float_bvt::relation` for `LT`, `LE` and `EQ`; `GT` and `GE` swap the
operands:
```cpp
    const equal_exprt bitwise_equal(src1, src2);
    const notequal_exprt signs_different(sign_bit(src1), sign_bit(src2));
    const binary_relation_exprt less_than1(
      typecast_exprt(typecast_exprt(src1, bv_typet(spec.width())),
        unsignedbv_typet(spec.width())), ID_lt, ...);
    const notequal_exprt less_than2(
      less_than1, and_exprt(sign_bit(src1), sign_bit(src2)));
    const if_exprt less_than3(signs_different, sign_bit(src1), less_than2);
    LT: and_exprt{less_than3, not_exprt(bitwise_equal),
                  not_exprt(both_zero), not_exprt(nan)}
    LE: and_exprt(or_exprt{less_than3, both_zero, bitwise_equal}, not_exprt(nan))
    EQ: and_exprt(or_exprt(bitwise_equal, both_zero), not_exprt(nan))
```
-/
def relationBase (src1 : BV) (rel : Relt) (src2 : BV) : Bool :=
  let both_zero := isZero src1 && isZero src2
  let nan := isnan sp src1 || isnan sp src2
  let bitwise_equal := decide (src1 = src2)
  let signs_different := signBit src1 != signBit src2
  let less_than1 := src1.ult src2
  let less_than2 := less_than1 != (signBit src1 && signBit src2)
  let less_than3 := if signs_different then signBit src1 else less_than2
  match rel with
  | .lt => less_than3 && !bitwise_equal && !both_zero && !nan
  | .le => (less_than3 || both_zero || bitwise_equal) && !nan
  | .eq => (bitwise_equal || both_zero) && !nan
  | _ => false

/-- `float_bvt::relation`: `GT` and `GE` are `LT` and `LE` with the operands
swapped. -/
def relation (src1 : BV) (rel : Relt) (src2 : BV) : Bool :=
  match rel with
  | .gt => relationBase sp src2 .lt src1
  | .ge => relationBase sp src2 .le src1
  | r => relationBase sp src1 r src2

end FloatBv
