/-
Module: Conversion to an integer, rounding toward zero

What `float_utilst::to_integer` computes under its precondition
`round_to_zero`: the magnitude of the value truncated toward zero, as a
`dest`-bit number.  A magnitude of `2^n` or more, with `n = max (f + 1) dest`
the width the shifter works in, becomes `0`, not the low bits (the
conversion is undefined in C for such values, and `cbmc` checks for them
separately).  NaN and infinity give `0`.  Signed conversion negates the
result for a negative sign (two's complement); unsigned conversion does
not: the result for a negative float is the magnitude.  Models no code.
-/

import Floatbv.Spec.Format

namespace Floatbv

namespace FSpec

variable (sp : FSpec)

/-- `-qmin`: the number of fractional bits of a scaled magnitude, so that
`N / 2^fracBits` is the value truncated toward zero. -/
def fracBits : Nat := sp.bias + sp.f - 1

end FSpec

/-- The integer part of a finite scaled magnitude. -/
def truncN (sp : FSpec) (N : Nat) : Nat := N / 2 ^ sp.fracBits

/-- The magnitude `to_integer` returns, modulo `2^dest`. -/
def toIntMag (sp : FSpec) (dest : Nat) : FVal → Nat
  | .fin _ N =>
    (if truncN sp N < 2 ^ max (sp.f + 1) dest then truncN sp N else 0) % 2 ^ dest
  | _ => 0

/-- What `to_integer(src, dest, is_signed)` returns, as an integer in
`[0, 2^dest)`. -/
def toIntegerSpec (sp : FSpec) (dest : Nat) (signed : Bool) (v : FVal) : Int :=
  let m : Int := toIntMag sp dest v
  (match v with
    | .fin true _ => if signed then -m else m
    | _ => m) % (2 : Int) ^ dest

/-- In range, the result is the truncated value modulo `2^dest`: two's
complement for signed conversion, and the magnitude (for negative values
too) for unsigned conversion. -/
theorem toIntegerSpec_of_lt (sp : FSpec) (dest : Nat) (signed neg : Bool) (N : Nat)
    (h : truncN sp N < 2 ^ dest) :
    toIntegerSpec sp dest signed (.fin neg N) =
      (if neg && signed then -(truncN sp N : Int) else (truncN sp N : Int)) %
        (2 : Int) ^ dest := by
  have h2 : truncN sp N < 2 ^ max (sp.f + 1) dest :=
    Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
  have h3 : truncN sp N % 2 ^ dest = truncN sp N := Nat.mod_eq_of_lt h
  unfold toIntegerSpec toIntMag
  simp only [h2, ite_true, h3]
  cases neg <;> cases signed <;> simp

end Floatbv
