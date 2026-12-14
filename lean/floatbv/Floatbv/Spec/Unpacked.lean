/-
Module: What an unpacked float denotes

`UFloat` mirrors the C++ struct `unbiased_floatt` (`Impl/Unpack.lean`);
this module only says what one denotes, so it is part of the specification.

An unbiased float has a fraction with the binary point after its top bit
and a signed (two's-complement) exponent: the value is
`fraction * 2^(exponent - (|fraction| - 1))`.  The `NaN` flag takes
precedence over `infinity`, which takes precedence over the fraction.
`zero` is not part of the value; `round_and_pack` ignores it.
-/

import Floatbv.Spec.Round
import Floatbv.Impl.Unpack

namespace Floatbv

open Flattening

/-- The exact value of an unbiased float under an assignment. -/
def ufVal (σ : Asg) (u : UFloat) : XVal :=
  if u.NaN.eval σ then .nan
  else if u.infinity.eval σ then .inf (u.sign.eval σ)
  else .fin (u.sign.eval σ) (toNat σ u.fraction)
    (toInt σ u.exponent - ((u.fraction.length : Int) - 1))

/-- A finite pattern's value, as an exact value. -/
def FVal.toX (sp : FSpec) : FVal → XVal
  | .nan => .nan
  | .inf s => .inf s
  | .fin s N => .fin s N sp.qmin

/-- Two exact values denote the same number (same sign for zero, too). -/
def XVal.Same : XVal → XVal → Prop
  | .nan, .nan => True
  | .inf s, .inf t => s = t
  | .fin s M X, .fin t M' X' =>
    s = t ∧ (M : Int) * 2 ^ (X - min X X').toNat = (M' : Int) * 2 ^ (X' - min X X').toNat
  | _, _ => False

end Floatbv
