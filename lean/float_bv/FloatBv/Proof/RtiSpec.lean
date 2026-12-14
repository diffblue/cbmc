/-
Module: facts about the specification of `round_to_integral`

The smallest subnormal is `2^(-d)` with `d = bias + f - 1`; the scaled
magnitude of `1` is `2^d`, of `0.5` is `2^(d-1)`.  `onePacked` and
`halfPacked` are the patterns of `1` and `0.5`.
-/

import FloatBv.Proof.RtiBV
import Floatbv.Proof.Relation

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

theorem qmin_neg : sp.qmin < 0 := by
  have := sp.hf
  have : 1 ≤ sp.bias := by
    unfold FSpec.bias
    have : 2 ^ 1 ≤ 2 ^ (sp.e - 1) := Nat.pow_le_pow_right (by decide) (by have := sp.he; omega)
    omega
  unfold FSpec.qmin; omega

/-- `d = -qmin = bias + f - 1`. -/
theorem neg_qmin : (-sp.qmin).toNat = sp.bias + sp.f - 1 := by
  have := sp.hf
  have : 1 ≤ sp.bias := by
    unfold FSpec.bias
    have : 2 ^ 1 ≤ 2 ^ (sp.e - 1) := Nat.pow_le_pow_right (by decide) (by have := sp.he; omega)
    omega
  unfold FSpec.qmin; omega

theorem one_le_bias : 1 ≤ sp.bias := by
  unfold FSpec.bias
  have : 2 ^ 1 ≤ 2 ^ (sp.e - 1) := Nat.pow_le_pow_right (by decide) (by have := sp.he; omega)
  omega

theorem bias_lt_maxExp : sp.bias + 1 < sp.maxExp := by
  unfold FSpec.bias FSpec.maxExp
  have h1 : 2 ^ (sp.e - 1) * 2 = 2 ^ sp.e := by rw [← Nat.pow_succ]; congr 1; have := sp.he; omega
  have h2 : 2 ^ 1 ≤ 2 ^ (sp.e - 1) := Nat.pow_le_pow_right (by decide) (by have := sp.he; omega)
  omega

/-- Finite scaled magnitudes are at most `maxN`. -/
theorem scaledMag_le_maxN (E F : Nat) (hE : E < sp.maxExp) (hF : F < 2 ^ sp.f) :
    scaledMag sp.f E F ≤ sp.maxN := by
  refine Nat.le_of_not_lt fun h => ?_
  have hmax : sp.maxExp - 1 < sp.maxExp := by have := maxExp_pos sp; omega
  have hF2 : 2 ^ sp.f - 1 < 2 ^ sp.f := by have := Nat.two_pow_pos sp.f; omega
  have := (scaledMag_lt_iff hF2 hF).mpr h
  have h3 : 2 ^ sp.f * E ≤ 2 ^ sp.f * (sp.maxExp - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The fields of a pattern that is a key `K` below the sign bit plus the sign. -/
theorem fields_of_key (a : BV) (K : Nat) (s : Bool) (hK : K < 2 ^ (sp.f + sp.e))
    (hv : a.v = K + 2 ^ (sp.f + sp.e) * s.toNat) :
    a.sgn sp = s ∧ a.expo sp = K / 2 ^ sp.f ∧ a.frac sp = K % 2 ^ sp.f := by
  have hp := Nat.two_pow_pos sp.f
  have hq := Nat.two_pow_pos sp.e
  have hpow : 2 ^ (sp.f + sp.e) = 2 ^ sp.f * 2 ^ sp.e := Nat.pow_add _ _ _
  have hv' : a.v = K + 2 ^ sp.f * (2 ^ sp.e * s.toNat) := by rw [hv, hpow, Nat.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · unfold BV.sgn
    have : a.v / 2 ^ (sp.f + sp.e) = s.toNat := by
      rw [hv, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hK, Nat.zero_add]
    rw [this]; cases s <;> simp
  · unfold BV.expo
    rw [hv', Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    rw [Nat.div_lt_iff_lt_mul hp]; rw [hpow] at hK; rw [Nat.mul_comm]; exact hK
  · unfold BV.frac
    rw [hv', Nat.add_mul_mod_self_left]

/-- The key and magnitude of `one_packed`. -/
theorem one_key : onePacked sp = 0 + 2 ^ sp.f * sp.bias ∧ sp.bias < sp.maxExp ∧
    scaledMag sp.f sp.bias 0 = 2 ^ (sp.bias + sp.f - 1) := by
  have h1 := one_le_bias sp
  have h2 := bias_lt_maxExp sp
  refine ⟨by unfold onePacked; rw [Nat.mul_comm]; omega, by omega, ?_⟩
  unfold scaledMag
  rw [ite_neg' (by omega), Nat.add_zero, ← Nat.pow_add]
  congr 1; omega

/-- The key and magnitude of `half_packed`. -/
theorem half_key : ∃ Eh Fh, Fh < 2 ^ sp.f ∧ Eh < sp.maxExp ∧ halfPacked sp = Fh + 2 ^ sp.f * Eh ∧
    scaledMag sp.f Eh Fh = 2 ^ (sp.bias + sp.f - 2) := by
  have h1 := one_le_bias sp
  have h2 := bias_lt_maxExp sp
  have hf := sp.hf
  unfold halfPacked
  by_cases hb : 2 ≤ sp.bias
  · refine ⟨sp.bias - 1, 0, Nat.two_pow_pos _, by omega, ?_, ?_⟩
    · rw [ite_pos' hb]; rw [Nat.mul_comm]; omega
    · unfold scaledMag
      rw [ite_neg' (by omega), Nat.add_zero, ← Nat.pow_add]
      congr 1; omega
  · refine ⟨0, 2 ^ (sp.f - 1), ?_, maxExp_pos sp, ?_, ?_⟩
    · exact Nat.pow_lt_pow_right (by decide) (by omega)
    · rw [ite_neg' hb]; omega
    · unfold scaledMag
      rw [ite_pos' rfl]
      congr 1; omega

end FloatBv
