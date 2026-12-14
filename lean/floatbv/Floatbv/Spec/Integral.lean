/-
Module: IEEE 754 `roundToIntegral`

`roundToIntegral(x)` (IEEE 754-2019 §5.9) rounds `x` to an integral value
in the same format, in the rounding mode in force: to nearest with ties
to even (`even`) or away from zero (`away`), toward zero, toward `+inf`
and toward `-inf`.  NaN and the infinities are unchanged, and so is a zero
(with its sign).  A finite value that rounds to zero keeps its sign.

On scaled magnitudes (`Spec/Format.lean`), the integers are the multiples
of `2^fracBits`, since `1.0` has the scaled magnitude `2^(bias + f - 1)`.
The magnitude `N` is split into the integer part `q = N / 2^fracBits` and
the dropped fraction `r`; whether to round up is the decision `roundUp` of
`Spec/Round.lean` with `fracBits` dropped bits.  Rounding a magnitude up can
leave the finite range only in formats with so few exponent bits that
`2^f` is not finite (a magnitude between the largest power of two and the
largest finite value, rounded up in a mode that rounds up): the result is
then infinity, as for any overflow.  This module models no code.
-/

import Floatbv.Spec.Round
import Floatbv.Spec.ToInteger

namespace Floatbv

/-- IEEE `roundToIntegral` of a value in the mode `rm`. -/
def roundIntegral (sp : FSpec) (rm : RM) : FVal → FVal
  | .nan => .nan
  | .inf s => .inf s
  | .fin s N =>
    let q := N / 2 ^ sp.fracBits
    let r := N % 2 ^ sp.fracBits
    let N' := (q + (roundUp rm s q r sp.fracBits).toNat) * 2 ^ sp.fracBits
    if N' ≤ sp.maxN then .fin s N' else .inf s

theorem roundIntegral_nan (sp : FSpec) (rm : RM) : roundIntegral sp rm .nan = .nan := rfl

theorem roundIntegral_inf (sp : FSpec) (rm : RM) (s : Bool) :
    roundIntegral sp rm (.inf s) = .inf s := rfl

theorem fracBits_pos (sp : FSpec) : 1 ≤ sp.fracBits := by
  have h : 2 ^ 1 ≤ 2 ^ (sp.e - 1) := Nat.pow_le_pow_right (by decide) (by have := sp.he; omega)
  have := sp.hf
  unfold FSpec.fracBits FSpec.bias
  omega

/-- No rounding decision for an integral magnitude. -/
theorem roundUp_of_zero (rm : RM) (neg : Bool) (m0 d : Nat) :
    roundUp rm neg m0 0 d = false := by
  have : 0 < 2 ^ (d - 1) := Nat.two_pow_pos _
  cases rm <;> simp [roundUp] <;> omega

/-- An integral value stays: in particular a zero. -/
theorem roundIntegral_of_integral (sp : FSpec) (rm : RM) (s : Bool) (N : Nat)
    (hN : N % 2 ^ sp.fracBits = 0) (hmax : N ≤ sp.maxN) :
    roundIntegral sp rm (.fin s N) = .fin s N := by
  have hq : N / 2 ^ sp.fracBits * 2 ^ sp.fracBits = N := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hN)
  unfold roundIntegral
  simp only [hN, roundUp_of_zero rm s _ _, Bool.toNat_false, Nat.add_zero, hq]
  simp [hmax]

/-- Rounding toward zero truncates. -/
theorem roundIntegral_zero_mode (sp : FSpec) (s : Bool) (N : Nat) (hmax : N ≤ sp.maxN) :
    roundIntegral sp .zero (.fin s N) = .fin s (N / 2 ^ sp.fracBits * 2 ^ sp.fracBits) := by
  have : N / 2 ^ sp.fracBits * 2 ^ sp.fracBits ≤ N := Nat.div_mul_le_self _ _
  unfold roundIntegral
  simp [roundUp, Nat.le_trans this hmax]

end Floatbv
