/-
Module: The arithmetic of `to_integer`

The shifter of `to_integer` computes `(M * 2^k) / 2^dist` for a significand
`M` of `f + 1` bits, `k` zeros appended below it, and the shift distance
`dist` the subtractor produces from the unbiased exponent.  This module
shows that this is the integer part of the value, when that fits in the
`n = f + 1 + k` bits the shifter works in, and `0` when it does not.
-/

import Floatbv.Proof.Unpack
import Floatbv.Spec.ToInteger
import Floatbv.Proof.Relation

namespace Floatbv

open Flattening

theorem dist_small (n EX dw dist : Nat) (hn : n ≤ 2 ^ dw) (hEX : EX < n)
    (hd : (dist : Int) = ((n : Int) - 1 - EX) % (2 : Int) ^ dw) : dist = n - 1 - EX := by
  have hW : ((n : Int)) ≤ ((2 ^ dw : Nat) : Int) := by exact_mod_cast hn
  have hW' : ((2 ^ dw : Nat) : Int) = (2 : Int) ^ dw := by push_cast; rfl
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hd
  omega

theorem dist_big (n EX dw dist : Nat) (hn : n ≤ EX) (hEX : EX < 2 ^ dw)
    (hd : (dist : Int) = ((n : Int) - 1 - EX) % (2 : Int) ^ dw) : n ≤ dist := by
  have hW : ((EX : Int)) < ((2 ^ dw : Nat) : Int) := by exact_mod_cast hEX
  have hW' : ((2 ^ dw : Nat) : Int) = (2 : Int) ^ dw := by push_cast; rfl
  have h1 := Int.add_mul_emod_self_left ((n : Int) - 1 - EX) ((2 : Int) ^ dw) 1
  rw [Int.mul_one] at h1
  rw [← h1, Int.emod_eq_of_lt (by omega) (by omega)] at hd
  omega

theorem shift_cancel (M k f EX : Nat) (h : EX ≤ f + k) :
    M * 2 ^ k / 2 ^ (f + k - EX) = M * 2 ^ EX / 2 ^ f := by
  have h1 : M * 2 ^ k / 2 ^ (f + k - EX) =
      M * 2 ^ k * 2 ^ EX / (2 ^ (f + k - EX) * 2 ^ EX) :=
    (Nat.mul_div_mul_right _ _ (two_pow_pos EX)).symm
  have h2 : M * 2 ^ EX / 2 ^ f = M * 2 ^ EX * 2 ^ k / (2 ^ f * 2 ^ k) :=
    (Nat.mul_div_mul_right _ _ (two_pow_pos k)).symm
  rw [h1, h2, ← Nat.pow_add, ← Nat.pow_add, Nat.sub_add_cancel h]
  congr 1
  ac_rfl

theorem bias_pos (sp : FSpec) : 1 ≤ sp.bias := by
  have h : 2 ^ 1 ≤ 2 ^ (sp.e - 1) := Nat.pow_le_pow_right (by decide) (by have := sp.he; omega)
  unfold FSpec.bias; omega

theorem trunc_small (sp : FSpec) (E F : Nat) (hF : F < 2 ^ sp.f) (hE : E < sp.bias) :
    truncN sp (scaledMag sp.f E F) = 0 := by
  unfold truncN
  apply Nat.div_eq_of_lt
  have h1 := scaledMag_lt_pow sp.f E F hF
  have h2 : 2 ^ (sp.f + E) ≤ 2 ^ sp.fracBits :=
    Nat.pow_le_pow_right (by decide) (by unfold FSpec.fracBits; omega)
  omega

/-- `truncN` of a normal magnitude. -/
theorem trunc_normal (sp : FSpec) (E F : Nat) (hE : sp.bias ≤ E) (hE0 : E ≠ 0) :
    truncN sp (scaledMag sp.f E F) = (2 ^ sp.f + F) * 2 ^ (E - sp.bias) / 2 ^ sp.f := by
  unfold truncN scaledMag FSpec.fracBits
  rw [ite_neg' hE0]
  have h1 : 2 ^ (E - 1) = 2 ^ (E - sp.bias) * 2 ^ (sp.bias - 1) := by
    rw [← Nat.pow_add]; congr 1; have := bias_pos sp; omega
  have h2 : 2 ^ (sp.bias + sp.f - 1) = 2 ^ sp.f * 2 ^ (sp.bias - 1) := by
    rw [← Nat.pow_add]; congr 1; have := bias_pos sp; omega
  rw [h1, h2, ← Nat.mul_assoc]
  exact Nat.mul_div_mul_right _ _ (two_pow_pos _)

theorem toInt_core (sp : FSpec) (E F : Nat) (hE : E < 2 ^ sp.e) (hF : F < 2 ^ sp.f)
    (k dw dist : Nat) (hdw1 : sp.f + 1 + k ≤ 2 ^ dw) (hdw2 : sp.e ≤ dw)
    (hd : (dist : Int) = (((sp.f + 1 + k : Nat) : Int) - 1 - expVal sp E) % (2 : Int) ^ dw) :
    (if expVal sp E < 0 then 0 else
      (F + 2 ^ sp.f * (decide (E ≠ 0 ∧ E ≠ sp.maxExp)).toNat) * 2 ^ k / 2 ^ dist) =
    (if E = sp.maxExp then 0 else
      if truncN sp (scaledMag sp.f E F) < 2 ^ (sp.f + 1 + k) then
        truncN sp (scaledMag sp.f E F) else 0) := by
  have hb1 := bias_pos sp
  have hbm : sp.bias + 1 = 2 ^ (sp.e - 1) := by
    unfold FSpec.bias; have := two_pow_pos (sp.e - 1); omega
  have hmm : sp.maxExp + 1 = 2 ^ sp.e := by
    unfold FSpec.maxExp; have := two_pow_pos sp.e; omega
  have hee : 2 ^ sp.e = 2 * 2 ^ (sp.e - 1) := two_pow_e sp
  have hW : 2 ^ sp.e ≤ 2 ^ dw := Nat.pow_le_pow_right (by decide) hdw2
  have hFp := two_pow_pos sp.f
  by_cases hmax : E = sp.maxExp
  · have hneg : expVal sp E < 0 := by
      have := maxExp_pos sp
      unfold expVal
      have h0 : E ≠ 0 := by omega
      simp only [hmax, ite_true]
      have : (0 : Int) < 2 ^ (sp.e - 1) := by exact_mod_cast two_pow_pos _
      omega
    rw [ite_pos' hneg, ite_pos' hmax]
  · by_cases h0 : E = 0
    · subst h0
      have hex : expVal sp 0 = 1 - sp.bias := by unfold expVal; simp
      have hid : (decide (0 ≠ 0 ∧ 0 ≠ sp.maxExp)).toNat = 0 := by simp
      rw [hid, ite_neg' hmax, trunc_small sp 0 F hF (by omega), hex]
      by_cases hn : (1 : Int) - sp.bias < 0
      · rw [ite_pos' hn]; simp
      · rw [ite_neg' hn]
        have hb : sp.bias = 1 := by omega
        rw [hex, hb] at hd
        have hd' : dist = sp.f + k := by
          have := dist_small (sp.f + 1 + k) 0 dw dist hdw1 (by omega) (by simpa using hd)
          omega
        rw [hd']
        have : 0 < 2 ^ (sp.f + 1 + k) := two_pow_pos _
        simp only [Nat.mul_zero, Nat.add_zero, this, ite_true]
        rw [Nat.div_eq_of_lt]
        rw [Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right hF (two_pow_pos _)
    · have hid : (decide (E ≠ 0 ∧ E ≠ sp.maxExp)).toNat = 1 := by simp [h0, hmax]
      rw [hid, ite_neg' hmax]
      have hex : expVal sp E = (E : Int) - sp.bias := by unfold expVal; simp [h0, hmax]
      by_cases hlt : E < sp.bias
      · have hn : expVal sp E < 0 := by rw [hex]; omega
        rw [ite_pos' hn, trunc_small sp E F hF hlt]
        have : 0 < 2 ^ (sp.f + 1 + k) := two_pow_pos _
        simp [this]
      · have hn : ¬ expVal sp E < 0 := by rw [hex]; omega
        rw [ite_neg' hn, trunc_normal sp E F (by omega) h0]
        obtain ⟨X, hX⟩ : ∃ X, X = E - sp.bias := ⟨_, rfl⟩
        have hXi : (E : Int) - sp.bias = (X : Int) := by omega
        rw [hex, hXi] at hd
        rw [← hX]
        have hXW : X < 2 ^ dw := by
          have : X < 2 ^ sp.e := by omega
          omega
        by_cases hXn : X < sp.f + 1 + k
        · have hd' := dist_small (sp.f + 1 + k) X dw dist hdw1 hXn hd
          have hd'' : dist = sp.f + k - X := by omega
          rw [hd'', Nat.mul_comm (2 ^ sp.f) 1, Nat.one_mul]
          rw [shift_cancel _ k sp.f X (by omega)]
          rw [Nat.add_comm F (2 ^ sp.f)]
          have hlt2 : (2 ^ sp.f + F) * 2 ^ X / 2 ^ sp.f < 2 ^ (sp.f + 1 + k) := by
            rw [Nat.div_lt_iff_lt_mul hFp]
            have h1 : (2 ^ sp.f + F) < 2 ^ (sp.f + 1) := by rw [Nat.pow_succ]; omega
            calc (2 ^ sp.f + F) * 2 ^ X < 2 ^ (sp.f + 1) * 2 ^ X :=
                  Nat.mul_lt_mul_of_pos_right h1 (two_pow_pos _)
              _ = 2 ^ (X + 1) * 2 ^ sp.f := by
                  rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
              _ ≤ 2 ^ (sp.f + 1 + k) * 2 ^ sp.f :=
                  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
          rw [ite_pos' hlt2]
        · have hbig := dist_big (sp.f + 1 + k) X dw dist (by omega) hXW hd
          have hq : ¬ (2 ^ sp.f + F) * 2 ^ X / 2 ^ sp.f < 2 ^ (sp.f + 1 + k) := by
            intro hlt2
            rw [Nat.div_lt_iff_lt_mul hFp] at hlt2
            have h1 : 2 ^ sp.f * 2 ^ X ≤ (2 ^ sp.f + F) * 2 ^ X :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : 2 ^ (sp.f + 1 + k) ≤ 2 ^ X := Nat.pow_le_pow_right (by decide) (by omega)
            have h3 : 2 ^ (sp.f + 1 + k) * 2 ^ sp.f ≤ 2 ^ X * 2 ^ sp.f :=
              Nat.mul_le_mul_right _ h2
            have h4 : 2 ^ sp.f * 2 ^ X = 2 ^ X * 2 ^ sp.f := Nat.mul_comm _ _
            omega
          rw [ite_neg' hq]
          have h5 : (2 ^ sp.f + F) * 2 ^ k < 2 ^ dist := by
            have h1 : 2 ^ sp.f + F < 2 ^ (sp.f + 1) := by rw [Nat.pow_succ]; omega
            calc (2 ^ sp.f + F) * 2 ^ k < 2 ^ (sp.f + 1) * 2 ^ k :=
                  Nat.mul_lt_mul_of_pos_right h1 (two_pow_pos _)
              _ = 2 ^ (sp.f + 1 + k) := by rw [← Nat.pow_add]
              _ ≤ 2 ^ dist := Nat.pow_le_pow_right (by decide) hbig
          rw [Nat.mul_one, Nat.add_comm F]
          exact Nat.div_eq_of_lt h5

end Floatbv
