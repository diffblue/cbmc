/-
Module: the arithmetic of the rounder on a normalized, padded fraction

`A` is the fraction after normalization and padding, a `W`-bit number with
its top bit set; its exponent is `E1`.  `denormalization_shift`,
`round_fraction`, `round_exponent` and `bias` then compute a number
`MN = A / 2^T + inc` (`T = D + extra` bits dropped, `D` of them by the
denormalization shift) times `2^(E1 + bias - 1)`, or `MN` itself in the
subnormal range.  This module proves that, and when it overflows.
-/

import FloatBv.Proof.RounderArith

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

theorem layer1 (rm : RM) (neg : Bool) (W A D R extra m0 MN F2 : Nat) (E1 Ed Ed' : Int)
    (hW : sp.f + 3 ≤ W) (hA1 : 2 ^ (W - 1) ≤ A) (hA2 : A < 2 ^ W)
    (hextra : extra = W - (sp.f + 1))
    (hD : D = if 1 - (sp.bias : Int) ≤ E1 then 0 else (1 - (sp.bias : Int) - E1).toNat)
    (hR : R = (A / 2 ^ D) ||| (if A % 2 ^ D = 0 then 0 else 1))
    (hm0 : m0 = R / 2 ^ extra) (hMN : MN = m0 + incN rm neg R extra)
    (hF2 : F2 = if MN = 2 ^ (sp.f + 1) then 2 ^ sp.f else MN)
    (hEd : Ed = if 1 - (sp.bias : Int) ≤ E1 then E1 else -(sp.bias : Int))
    (hEd' : Ed' = Ed + if MN = 2 ^ (sp.f + 1) ∨ (m0 < 2 ^ sp.f ∧ MN = 2 ^ sp.f) then 1 else 0) :
    R < 2 ^ W ∧ m0 < 2 ^ (sp.f + 1) ∧ MN ≤ 2 ^ (sp.f + 1) ∧
    ((2 ^ sp.f ≤ F2 ∧ 1 - (sp.bias : Int) ≤ Ed') ∨ (F2 < 2 ^ sp.f ∧ Ed' = -(sp.bias : Int))) ∧
    (if 2 ^ sp.f ≤ F2 then F2 * 2 ^ ((Ed' + sp.bias - 1).toNat) else F2) =
      MN * 2 ^ (if 1 - (sp.bias : Int) ≤ E1 then (E1 + sp.bias - 1).toNat else 0) ∧
    (((sp.maxExp : Int) - sp.bias ≤ Ed' ∧ F2 ≠ 0) ↔
      sp.maxN < MN * 2 ^ (if 1 - (sp.bias : Int) ≤ E1 then (E1 + sp.bias - 1).toNat else 0)) := by
  have hQ := Nat.two_pow_pos sp.f
  have hQ2 : 2 ^ (sp.f + 1) = 2 * 2 ^ sp.f := by rw [Nat.pow_succ']
  have hb1 := bias_ge1 sp
  have hx : 2 ≤ extra := by omega
  have hst : (if A % 2 ^ D = 0 then 0 else 1) ≤ 1 := by split <;> omega
  have hR2 : R < 2 ^ W := by
    rw [hR]
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hA2
    · have : 2 ^ 1 ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega)
      simp at this; omega
  have hm0A : m0 = A / 2 ^ (D + extra) := by
    rw [hm0, hR]; exact (denorm_triple A D extra hx).1
  have hinc : incN rm neg R extra = (roundUp rm neg (A / 2 ^ (D + extra)) (A % 2 ^ (D + extra))
      (D + extra)).toNat := by
    unfold incN; rw [inc_eq rm neg A D extra R hx hR]
  have hincle : incN rm neg R extra ≤ 1 := incN_le rm neg R extra
  have hmaxN := maxN_eq sp
  have hmb := maxExp_bias_eq sp
  have hmx := maxExp_ge3 sp
  have hW1 : 2 ^ W = 2 ^ (sp.f + 1) * 2 ^ extra := by rw [← Nat.pow_add]; congr 1; omega
  have hW2 : 2 ^ (W - 1) = 2 ^ sp.f * 2 ^ extra := by rw [← Nat.pow_add]; congr 1; omega
  by_cases hn : 1 - (sp.bias : Int) ≤ E1
  · -- normal
    have hD0 : D = 0 := by rw [hD]; simp [hn]
    have hT : D + extra = extra := by omega
    have hm0' : m0 = A / 2 ^ extra := by rw [hm0A, hT]
    have hPe := Nat.two_pow_pos extra
    have hlo : 2 ^ sp.f ≤ m0 := by
      rw [hm0', Nat.le_div_iff_mul_le hPe]; rw [← hW2]; exact hA1
    have hhi : m0 < 2 ^ (sp.f + 1) := by
      rw [hm0', Nat.div_lt_iff_lt_mul hPe]; rw [← hW1]; exact hA2
    have hEd1 : Ed = E1 := by rw [hEd]; simp [hn]
    have hEp : (if 1 - (sp.bias : Int) ≤ E1 then (E1 + sp.bias - 1).toNat else 0) =
        (E1 + sp.bias - 1).toNat := by simp [hn]
    rw [hEp]
    have hnd : ¬ (m0 < 2 ^ sp.f ∧ MN = 2 ^ sp.f) := fun h => by omega
    refine ⟨hR2, hhi, by omega, ?_, ?_, ?_⟩
    · by_cases hc : MN = 2 ^ (sp.f + 1)
      · left
        have hF : F2 = 2 ^ sp.f := by rw [hF2]; simp [hc]
        have hd' : Ed' = Ed + 1 := by rw [hEd']; simp [hc]
        omega
      · left
        have hF : F2 = MN := by rw [hF2]; simp [hc]
        have hd' : Ed' = Ed := by rw [hEd']; simp [hc, hnd]
        omega
    · by_cases hc : MN = 2 ^ (sp.f + 1)
      · have hF : F2 = 2 ^ sp.f := by rw [hF2]; simp [hc]
        have hd' : Ed' = Ed + 1 := by rw [hEd']; simp [hc]
        rw [hF, hd', hEd1]
        simp only [Nat.le_refl, ite_true]
        rw [hc, hQ2]
        have : (E1 + 1 + sp.bias - 1).toNat = (E1 + sp.bias - 1).toNat + 1 := by omega
        rw [this, Nat.pow_succ]
        ac_rfl
      · have hF : F2 = MN := by rw [hF2]; simp [hc]
        have hd' : Ed' = Ed := by rw [hEd']; simp [hc, hnd]
        rw [hF, hd', hEd1]
        have : 2 ^ sp.f ≤ MN := by omega
        simp [this]
    · have hgen := overflow_nat (2 ^ sp.f) (sp.maxExp - 2) (E1 + sp.bias - 1).toNat MN hQ
        (by omega) (by omega)
      simp only [← hQ2] at hgen
      rw [hmaxN, ← hgen]
      by_cases hc : MN = 2 ^ (sp.f + 1)
      · have hF : F2 = 2 ^ sp.f := by rw [hF2]; simp [hc]
        have hd' : Ed' = Ed + 1 := by rw [hEd']; simp [hc]
        rw [hd', hEd1]
        simp only [hc, ite_true]
        constructor
        · intro h; omega
        · intro h; refine ⟨by omega, by omega⟩
      · have hF : F2 = MN := by rw [hF2]; simp [hc]
        have hd' : Ed' = Ed := by rw [hEd']; simp [hc, hnd]
        rw [hd', hEd1]
        simp only [hc, ite_false]
        constructor
        · intro h; omega
        · intro h; refine ⟨by omega, by omega⟩
  · -- subnormal
    have hD1 : D = (1 - (sp.bias : Int) - E1).toNat := by rw [hD]; simp [hn]
    have hDp : 1 ≤ D := by omega
    have hEd1 : Ed = -(sp.bias : Int) := by rw [hEd]; simp [hn]
    have hEp : (if 1 - (sp.bias : Int) ≤ E1 then (E1 + sp.bias - 1).toNat else 0) = 0 := by
      simp [hn]
    rw [hEp, Nat.pow_zero, Nat.mul_one]
    have hm0lt : m0 < 2 ^ sp.f := by
      rw [hm0A, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      have : 2 ^ (sp.f + 1 + extra) ≤ 2 ^ (sp.f + (D + extra)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have e1 : 2 ^ sp.f * 2 ^ (D + extra) = 2 ^ (sp.f + (D + extra)) := (Nat.pow_add _ _ _).symm
      have e2 : 2 ^ W ≤ 2 ^ (sp.f + (D + extra)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [e1]; exact Nat.lt_of_lt_of_le hA2 e2
    have hnc : ¬ MN = 2 ^ (sp.f + 1) := by omega
    have hmn : MN ≤ 2 ^ sp.f := by omega
    refine ⟨hR2, by omega, by omega, ?_, ?_, ?_⟩
    · by_cases hc : MN = 2 ^ sp.f
      · left
        have hF : F2 = 2 ^ sp.f := by rw [hF2]; simp [hc]
        have hd' : Ed' = Ed + 1 := by rw [hEd']; simp [hc, hm0lt]
        omega
      · right
        have hF : F2 = MN := by rw [hF2]; simp [hnc]
        have hd' : Ed' = Ed := by rw [hEd']; simp [hnc, hc]
        omega
    · by_cases hc : MN = 2 ^ sp.f
      · have hF : F2 = 2 ^ sp.f := by rw [hF2]; simp [hc]
        have hd' : Ed' = Ed + 1 := by rw [hEd']; simp [hc, hm0lt]
        rw [hF, hd', hEd1, hc]
        simp only [Nat.le_refl, ite_true]
        have : (-(sp.bias : Int) + 1 + sp.bias - 1).toNat = 0 := by omega
        rw [this]; simp
      · have hF : F2 = MN := by rw [hF2]; simp [hnc]
        have : ¬ 2 ^ sp.f ≤ MN := by omega
        rw [hF]
        simp only [this, ite_false]
    · have hd' : Ed' ≤ 1 - (sp.bias : Int) := by
        by_cases hc : MN = 2 ^ sp.f
        · have : Ed' = Ed + 1 := by rw [hEd']; simp [hc, hm0lt]
          omega
        · have : Ed' = Ed := by rw [hEd']; simp [hnc, hc]
          omega
      have hp2 : 2 ^ 1 ≤ 2 ^ (sp.e - 1) := Nat.pow_le_pow_right (by decide) (by have := sp.he; omega)
      have hf1 : 2 ^ sp.f ≤ sp.maxN := by
        rw [hmaxN]
        have : 2 ^ sp.f ≤ (2 ^ (sp.f + 1) - 1) * 2 ^ (sp.maxExp - 2) := by
          have := Nat.two_pow_pos (sp.maxExp - 2)
          calc 2 ^ sp.f ≤ 2 ^ (sp.f + 1) - 1 := by omega
            _ = (2 ^ (sp.f + 1) - 1) * 1 := by rw [Nat.mul_one]
            _ ≤ _ := Nat.mul_le_mul_left _ this
        exact this
      constructor
      · intro h; omega
      · intro h; omega

end FloatBv
