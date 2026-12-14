/-
Module: What `div` is to compute

IEEE 754-2019 §6.1 (NaN), §6.3 (signs), §7.2 (invalid operation: `0/0`,
`inf/inf`), §7.3 (division by zero: `x/0 = ±inf` for finite non-zero `x`)
and §4.3 (rounding).  The exact quotient of two finite values is rational,
so rounding is stated for a quotient `N/D * 2^X` of natural numbers:
`roundMagQ0` is `roundMag` for the rational `N/D * 2^X >= 2^X`, i.e. for
`D <= N`.  `roundMagQ0 N 1 X = roundMag N X` (`roundMagQ0_one`), and
`roundMagQ0` depends only on the value of the rational (`roundMagQ0_eq`).
`roundMagQ` accepts any positive `N`, `D` by writing the quotient with a
numerator at least `D`.  This module models no code.
-/

import Floatbv.Spec.Unpacked

namespace Floatbv

open Flattening

/-- Whether to round up the magnitude `m0 + r/den` (`0 <= r < den`) given the
sign, as `roundUp` does for the dropped bits `r` of `2^d`: `den = 2^d`. -/
def roundUpQ (rm : RM) (neg : Bool) (m0 r den : Nat) : Bool :=
  match rm with
  | .even => decide (den < 2 * r) || (decide (2 * r = den) && m0 % 2 == 1)
  | .away => decide (den ≤ 2 * r)
  | .zero => false
  | .plusInf => !neg && decide (0 < r)
  | .minusInf => neg && decide (0 < r)

/-- The scaled magnitude of the rational `N / D * 2^X`, `D <= N`, rounded to
the format, before the overflow check.  `p` is the exponent of the top bit
of the value; the result has `f + 1` significant bits, or fewer at the bottom
of the subnormal range; the value is `x = (m0 + r/den) * 2^q`. -/
def roundMagFin (sp : FSpec) (rm : RM) (neg : Bool) (num den : Nat) (q : Int) : Nat :=
  let m0 := num / den
  (m0 + (roundUpQ rm neg m0 (num % den) den).toNat) * 2 ^ (q - sp.qmin).toNat

/-- The scaled magnitude of the rational `N / D * 2^X`, `D <= N`, rounded to
the format, before the overflow check.  `p` is the exponent of the top bit of
the value, the result is `m * 2^(q - qmin)` where `m` is the value in units
of `2^q`, `q = max qmin (p - f)`, rounded by the dropped fraction
`num/den` of such a unit. -/
def roundMagQ0 (sp : FSpec) (rm : RM) (neg : Bool) (N D : Nat) (X : Int) : Nat :=
  let p : Int := X + (Nat.log2 (N / D) : Nat)
  let q : Int := max sp.qmin (p - sp.f)
  let sh : Int := X - q
  roundMagFin sp rm neg (N * 2 ^ sh.toNat) (D * 2 ^ (-sh).toNat) q

/-- `roundMagQ0` for any positive `N`, `D`: the quotient is written with the
numerator `N * 2^k`, `k` the width of `D`, which is at least `D`. -/
def roundMagQ (sp : FSpec) (rm : RM) (neg : Bool) (N D : Nat) (X : Int) : Nat :=
  if N = 0 then 0
  else roundMagQ0 sp rm neg (N * 2 ^ (Nat.log2 D + 1)) D (X - ((Nat.log2 D + 1 : Nat) : Int))

/-- IEEE rounding of the quotient `(-1)^neg * N / D * 2^X`, with the overflow
rule of the C++ (finding G1). -/
def roundValQ (sp : FSpec) (rm : RM) (neg : Bool) (N D : Nat) (X : Int) : FVal :=
  let Nm := roundMagQ sp rm neg N D X
  if Nm ≤ sp.maxN then .fin neg Nm
  else if overflowToInfCpp rm neg then .inf neg else .fin neg sp.maxN

/-- What `float_utilst::div` returns for operands denoting `a` and `b` in
rounding mode `rm`: NaN if an operand is NaN, `0/0` or `inf/inf`; an
infinity of the XOR of the signs for `x/0` (`x` non-zero) and `inf/x`; a
zero of the XOR of the signs for `x/inf` and `0/x`; otherwise the rounding of
the exact quotient of the scaled magnitudes (the exponents cancel). -/
def divSpec (sp : FSpec) (rm : RM) : FVal → FVal → FVal
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf _, .inf _ => .nan
  | .inf s, .fin t _ => .inf (xor s t)
  | .fin s _, .inf t => .fin (xor s t) 0
  | .fin s N, .fin t D =>
    if D = 0 then (if N = 0 then .nan else .inf (xor s t))
    else if N = 0 then .fin (xor s t) 0
    else roundValQ sp rm (xor s t) N D 0

end Floatbv
