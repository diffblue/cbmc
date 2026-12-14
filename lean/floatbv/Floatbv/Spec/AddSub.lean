/-
Module: What `add` and `sub` are to compute (IEEE 754-2019 §6.1, §6.3, §7.2)

`addSubSpec sp rm subtract x y` is `x + y` or `x - y` on decoded patterns:

* a NaN operand gives NaN (§6.2); `inf + (-inf)` is invalid and gives NaN
  (§7.2); an infinity and a finite operand give the infinity;
* for finite operands the exact sum `S` is rounded (`roundValCpp`: IEEE
  rounding with the overflow rule of the C++, finding G1);
* if the exact sum is zero, §6.3 gives it the sign of the operands when
  they agree (`x + x` and `x - (-x)` keep the sign of `x`), and otherwise
  `+0`, except `-0` in round-toward-negative.

`x - y` is `x + (-y)` (§5.4.1: `subtraction(x, y)` is `addition(x, negate(y))`
as far as the sign of a zero result goes).  The exact sum is expressed in
units of the smallest subnormal `2^(1 - bias - f)` (`FSpec.qmin`), so that
rounding it is `roundValCpp` of an `XVal.fin`.
-/

import Floatbv.Spec.Round

namespace Floatbv

open Flattening

/-- `-x`: flips the sign (of NaN too, which is irrelevant). -/
def FVal.flip : FVal → FVal
  | .nan => .nan
  | .inf s => .inf (!s)
  | .fin s N => .fin (!s) N

/-- The sign of an exact zero sum of operands with signs `s` and `t`. -/
def addZeroSign (rm : RM) (s t : Bool) : Bool :=
  if s = t then s else decide (rm = .minusInf)

/-- The exact result of `x + y`, as something `roundValCpp` can round. -/
def addExact (sp : FSpec) (rm : RM) : FVal → FVal → XVal
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf s, .inf t => if s = t then .inf s else .nan
  | .inf s, .fin _ _ => .inf s
  | .fin _ _, .inf t => .inf t
  | .fin s N, .fin t M =>
    let v := FVal.signedMag s N + FVal.signedMag t M
    if v = 0 then .fin (addZeroSign rm s t) 0 sp.qmin
    else .fin (decide (v < 0)) v.natAbs sp.qmin

/-- `x + y` (`subtract = false`) or `x - y` (`subtract = true`) in mode `rm`. -/
def addSubSpec (sp : FSpec) (rm : RM) (subtract : Bool) (x y : FVal) : FVal :=
  roundValCpp sp rm (addExact sp rm x (if subtract then y.flip else y))

end Floatbv
