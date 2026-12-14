/-
Module: rounding depends on the value, not on its representation

`roundMag` of `M * 2^k` at exponent `X` is `roundMag` of `M` at `X + k`:
`M * 2^k * 2^X = M * 2^(X + k)`.  Used by `mul` (the fractions and
exponents of the unpacked operands are the scaled magnitudes of the values
divided by powers of two) and by `div`.
-/

import FloatBv.Proof.Rounder

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

theorem mul_log2_shift (M k : Nat) (hM : M ≠ 0) : Nat.log2 (M * 2 ^ k) = Nat.log2 M + k := by
  have hP := Nat.two_pow_pos k
  have h1 : M * 2 ^ k ≠ 0 := Nat.mul_ne_zero hM (by omega)
  have hlo : 2 ^ Nat.log2 M ≤ M := Nat.log2_self_le hM
  have hhi : M < 2 ^ (Nat.log2 M + 1) := Nat.lt_log2_self
  apply (Nat.log2_eq_iff h1).mpr
  constructor
  · calc 2 ^ (Nat.log2 M + k) = 2 ^ Nat.log2 M * 2 ^ k := Nat.pow_add _ _ _
      _ ≤ M * 2 ^ k := Nat.mul_le_mul_right _ hlo
  · calc M * 2 ^ k < 2 ^ (Nat.log2 M + 1) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hhi hP
      _ = 2 ^ (Nat.log2 M + k + 1) := by rw [← Nat.pow_add]; congr 1; omega

/-- `roundMag` only depends on the value `M * 2^X`. -/
theorem mul_roundMag_scale (rm : RM) (s : Bool) (M k : Nat) (X : Int) :
    roundMag sp rm s (M * 2 ^ k) X = roundMag sp rm s M (X + k) := by
  by_cases hM : M = 0
  · subst hM; simp [roundMag]
  have hP := Nat.two_pow_pos k
  have hM' : M * 2 ^ k ≠ 0 := Nat.mul_ne_zero hM (by omega)
  unfold roundMag
  simp only [hM, hM', ite_false, mul_log2_shift M k hM]
  unfold FSpec.qmin
  by_cases h1 : max (1 - (sp.bias : Int) - sp.f) (X + ((Nat.log2 M + k + 1 : Nat) : Int) -
      ((sp.f + 1 : Nat) : Int)) ≤ X
  · have h2 : max (1 - (sp.bias : Int) - sp.f) ((X + k) + ((Nat.log2 M + 1 : Nat) : Int) -
        ((sp.f + 1 : Nat) : Int)) ≤ X + k := by omega
    rw [ite_pos' h1, ite_pos' h2]
    have : (X + k - (1 - (sp.bias : Int) - sp.f)).toNat =
        (X - (1 - (sp.bias : Int) - sp.f)).toNat + k := by omega
    rw [this, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm (2 ^ k)]
  · rw [ite_neg' h1]
    by_cases h2 : max (1 - (sp.bias : Int) - sp.f) ((X + k) + ((Nat.log2 M + 1 : Nat) : Int) -
        ((sp.f + 1 : Nat) : Int)) ≤ X + k
    · -- the shift is exact
      rw [ite_pos' h2]
      obtain ⟨d, hd⟩ : ∃ d, d = (max (1 - (sp.bias : Int) - sp.f) (X + ((Nat.log2 M + k + 1 : Nat) : Int) -
          ((sp.f + 1 : Nat) : Int)) - X).toNat := ⟨_, rfl⟩
      rw [← hd]
      have hd1 : 1 ≤ d := by omega
      have hdk : d ≤ k := by omega
      obtain ⟨e1, e2⟩ := exact_inc M k d hdk
      have hz := roundUp_zero rm s (M * 2 ^ (k - d)) d hd1
      rw [e1, e2]
      rw [hz, Bool.toNat_false, Nat.add_zero]
      rw [Nat.mul_assoc, ← Nat.pow_add]
      congr 2
      omega
    · rw [ite_neg' h2]
      have hd : (max (1 - (sp.bias : Int) - sp.f) (X + ((Nat.log2 M + k + 1 : Nat) : Int) -
          ((sp.f + 1 : Nat) : Int)) - X).toNat =
          (max (1 - (sp.bias : Int) - sp.f) ((X + k) + ((Nat.log2 M + 1 : Nat) : Int) -
          ((sp.f + 1 : Nat) : Int)) - (X + k)).toNat + k := by omega
      have hq : max (1 - (sp.bias : Int) - sp.f) (X + ((Nat.log2 M + k + 1 : Nat) : Int) -
          ((sp.f + 1 : Nat) : Int)) = max (1 - (sp.bias : Int) - sp.f)
          ((X + k) + ((Nat.log2 M + 1 : Nat) : Int) - ((sp.f + 1 : Nat) : Int)) := by omega
      rw [hq] at hd ⊢
      generalize hd' : (max (1 - (sp.bias : Int) - sp.f) ((X + k) + ((Nat.log2 M + 1 : Nat) : Int) -
          ((sp.f + 1 : Nat) : Int)) - (X + k)).toNat = d' at hd
      have hd1 : 1 ≤ d' := by omega
      rw [hd]
      have e1 : M * 2 ^ k / 2 ^ (d' + k) = M / 2 ^ d' := by
        rw [Nat.pow_add, Nat.mul_div_mul_right _ _ hP]
      rw [scale_inc rm s M k d' hd1, e1]

end FloatBv
