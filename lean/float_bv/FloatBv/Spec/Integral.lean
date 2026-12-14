/-
Module: Truncation and rounding to integral, specified

`floorMag M X` is `⌊M * 2^X⌋`, the integer part of the magnitude of the
exact value `M * 2^X`.  It does not depend on how the value is written
(`floorMag_shift`).  This module models no code.
-/

import Floatbv.Spec.Round

namespace FloatBv

open Flattening Floatbv

/-- `⌊M * 2^X⌋` -/
def floorMag (M : Nat) (X : Int) : Nat :=
  if 0 ≤ X then M * 2 ^ X.toNat else M / 2 ^ (-X).toNat

theorem floorMag_shift (M k : Nat) (X : Int) :
    floorMag (M * 2 ^ k) X = floorMag M (X + k) := by
  unfold floorMag
  by_cases h1 : 0 ≤ X
  · have h2 : 0 ≤ X + k := by omega
    simp only [h1, h2, ite_true]
    have : (X + k).toNat = X.toNat + k := by omega
    rw [this, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm (2 ^ k)]
  · by_cases h2 : 0 ≤ X + k
    · simp only [h1, h2, ite_true, ite_false]
      have e2 : k = (X + k).toNat + (-X).toNat := by omega
      have e3 : M * 2 ^ k = M * 2 ^ (X + k).toNat * 2 ^ (-X).toNat := by
        rw [Nat.mul_assoc, ← Nat.pow_add, ← e2]
      rw [e3, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    · simp only [h1, h2, ite_false]
      have e2 : (-X).toNat = (-(X + k)).toNat + k := by omega
      rw [e2, Nat.pow_add, Nat.mul_comm (2 ^ (-(X + k)).toNat), Nat.mul_comm M, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]

/-- `roundToIntegral` of the magnitude `M * 2^X` in mode `rm` for a value of
sign `neg`: the integer part, plus one if `roundUp` (IEEE 754 rounding of
the dropped bits, `Spec/Round.lean`) says so. -/
def rtiMag (rm : RM) (neg : Bool) (M : Nat) (X : Int) : Nat :=
  if 0 ≤ X then M * 2 ^ X.toNat
  else
    let d := (-X).toNat
    let m0 := M / 2 ^ d
    m0 + (roundUp rm neg m0 (M % 2 ^ d) d).toNat

/-- IEEE `roundToIntegral(x, rm)`: the value rounded to an integer.  A
result beyond the largest finite value (which can only be a round up) is an
infinity: in the formats where `bias < f` it can occur. -/
def rtiSpec (sp : FSpec) (rm : RM) : FVal → FVal
  | .nan => .nan
  | .inf s => .inf s
  | .fin s N =>
    let NN := rtiMag rm s N sp.qmin * 2 ^ (-sp.qmin).toNat
    if NN ≤ sp.maxN then .fin s NN else .inf s

end FloatBv
