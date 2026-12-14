/-
Module: What `mul` is to compute

IEEE 754-2019 §6.1 (NaN), §6.3 (signs of zeros and infinities), §7.2
(invalid operation: `0 * inf`) and §4.3 (rounding): the product of two
exact values is NaN if an operand is NaN or if `0 * inf` is formed, an
infinity with the XOR of the signs if an operand is an infinity and the
other is not a zero, and otherwise the exact product, with the XOR of the
signs also for a zero; the result is the rounding of that exact value.
This module models no code.
-/

import Floatbv.Spec.Unpacked

namespace Floatbv

open Flattening

/-- The exact product of two exact values. -/
def xMul : XVal → XVal → XVal
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf s, .inf t => .inf (xor s t)
  | .inf s, .fin t M _ => if M = 0 then .nan else .inf (xor s t)
  | .fin s M _, .inf t => if M = 0 then .nan else .inf (xor s t)
  | .fin s M X, .fin t M' X' => .fin (xor s t) (M * M') (X + X')

/-- What `float_utilst::mul` returns for operands denoting `a` and `b` in
rounding mode `rm`: the rounding of the exact product (with the overflow
rule of the C++, finding G1). -/
def mulSpec (sp : FSpec) (rm : RM) (a b : FVal) : FVal :=
  roundValCpp sp rm (xMul (a.toX sp) (b.toX sp))

end Floatbv
