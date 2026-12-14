/-
Module: the rounder computes `roundMag`

The number `MN * 2^Ep` of `RounderCore.lean`, for a fraction `M` that
`normalization_shift` shifted up by `n - b` and `denormalization_shift`
padded and shifted, is the scaled magnitude `roundMag` of
`Spec/Round.lean` of `M * 2^X`.
-/

import FloatBv.Proof.RounderCore
import FloatBv.Proof.RoundToIntegral

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

theorem layer2 (rm : RM) (neg : Bool) (M b n pad W A D R extra m0 MN s' : Nat) (X E1 : Int)
    (hb1 : 1 ≤ b) (hlo : 2 ^ (b - 1) ≤ M) (hhi : M < 2 ^ b) (hbn : b ≤ n)
    (hW : W = n + pad) (hWf : sp.f + 3 ≤ W) (hs' : s' = (n - b) + pad) (hA : A = M * 2 ^ s')
    (hE1 : E1 = X + b - 1)
    (hextra : extra = W - (sp.f + 1))
    (hD : D = if 1 - (sp.bias : Int) ≤ E1 then 0 else (1 - (sp.bias : Int) - E1).toNat)
    (hR : R = (A / 2 ^ D) ||| (if A % 2 ^ D = 0 then 0 else 1))
    (hm0 : m0 = R / 2 ^ extra) (hMN : MN = m0 + incN rm neg R extra) :
    MN * 2 ^ (if 1 - (sp.bias : Int) ≤ E1 then (E1 + sp.bias - 1).toNat else 0) =
      roundMag sp rm neg M X := by
  have hM0 : M ≠ 0 := by
    have : 0 < 2 ^ (b - 1) := Nat.two_pow_pos _
    omega
  have hlog : Nat.log2 M + 1 = b := by
    have := (Nat.log2_eq_iff hM0).mpr (⟨hlo, by rwa [Nat.sub_add_cancel hb1]⟩ :
      2 ^ (b - 1) ≤ M ∧ M < 2 ^ (b - 1 + 1))
    omega
  have hx : 2 ≤ extra := by omega
  have hb1' := bias_ge1 sp
  have hm0A : m0 = A / 2 ^ (D + extra) := by
    rw [hm0, hR]; exact (denorm_triple A D extra hx).1
  have hinc : incN rm neg R extra = (roundUp rm neg (A / 2 ^ (D + extra)) (A % 2 ^ (D + extra))
      (D + extra)).toNat := by
    unfold incN; rw [inc_eq rm neg A D extra R hx hR]
  have hMN' : MN = A / 2 ^ (D + extra) +
      (roundUp rm neg (A / 2 ^ (D + extra)) (A % 2 ^ (D + extra)) (D + extra)).toNat := by
    rw [hMN, hm0A, hinc]
  obtain ⟨Ep, hEpdef⟩ : ∃ Ep, Ep = (if 1 - (sp.bias : Int) ≤ E1 then (E1 + sp.bias - 1).toNat else 0) :=
    ⟨_, rfl⟩
  rw [← hEpdef]
  have hDv : (1 - (sp.bias : Int) ≤ E1 ∧ D = 0 ∧ Ep = (E1 + sp.bias - 1).toNat) ∨
      (¬ 1 - (sp.bias : Int) ≤ E1 ∧ D = (1 - (sp.bias : Int) - E1).toNat ∧ Ep = 0) := by
    by_cases hn : 1 - (sp.bias : Int) ≤ E1
    · left; refine ⟨hn, ?_, ?_⟩
      · rw [hD]; simp [hn]
      · rw [hEpdef]; simp [hn]
    · right; refine ⟨hn, ?_, ?_⟩
      · rw [hD]; simp [hn]
      · rw [hEpdef]; simp [hn]
  clear hD hEpdef
  unfold roundMag
  simp only [hM0, ite_false, hlog]
  unfold FSpec.qmin
  have hT1 : 1 ≤ D + extra := by omega
  by_cases hle : D + extra ≤ s'
  · -- exact
    have hq : (max (1 - (sp.bias : Int) - sp.f) (X + (b : Int) - ((sp.f + 1 : Nat) : Int))) ≤ X := by
      omega
    rw [ite_pos' hq]
    obtain ⟨e1, e2⟩ := exact_inc M s' (D + extra) hle
    have hz : roundUp rm neg (A / 2 ^ (D + extra)) (A % 2 ^ (D + extra)) (D + extra) = false := by
      rw [hA, e2]; exact roundUp_zero rm neg _ _ hT1
    rw [hMN', hz, hA, e1, Bool.toNat_false, Nat.add_zero, Nat.mul_assoc, ← Nat.pow_add]
    congr 2
    omega
  · -- inexact
    have hq : ¬ (max (1 - (sp.bias : Int) - sp.f) (X + (b : Int) - ((sp.f + 1 : Nat) : Int))) ≤ X := by
      omega
    rw [ite_neg' hq]
    obtain ⟨d, hd⟩ : ∃ d, D + extra = d + s' := ⟨D + extra - s', by omega⟩
    have hd1 : 1 ≤ d := by omega
    have hdn : ((max (1 - (sp.bias : Int) - sp.f) (X + (b : Int) - ((sp.f + 1 : Nat) : Int))) - X).toNat
        = d := by
      omega
    simp only [hdn]
    have hs := scale_inc rm neg M s' d hd1
    rw [hMN', hd, hA, hs]
    have e1 : M * 2 ^ s' / 2 ^ (d + s') = M / 2 ^ d := by
      have hP := Nat.two_pow_pos s'
      rw [Nat.pow_add, Nat.mul_div_mul_right _ _ hP]
    rw [e1]
    congr 2
    omega

end FloatBv
