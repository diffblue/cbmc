/-
Module: bits of a pattern, for `round_to_integral` of a value of at least one

The pattern `v = F + 2^f * E + 2^(f+e) * s` of a value, with the fraction
`F`, the biased exponent `E`, and the sign `s`.  `round_to_integral` looks
at the bits `dr`, `dr - 1` and below of `v`, where `dr = f - (E - bias)`;
`ge1_bits` says they are the bits of the significand `2^f + F`.  The two
agree because the pattern differs from the significand by `2^f * (E - 1)`
(and the sign), which is a multiple of `2^dr`, and of `2^(dr+1)` unless
`dr = f`, when the exponent is `bias`, which is odd.
-/

import FloatBv.Proof.Bits
import Floatbv.Spec.Round
import FloatBv.Impl.Classify
import FloatBv.Proof.Classify
import FloatBv.Impl.RoundToIntegral

namespace FloatBv

theorem ge1_bits (f e E F s a b : Nat) (hf : f = a + 1 + b) (he : 1 ≤ e) (hF : F < 2 ^ f)
    (hE : b = 0 → E % 2 = 1) :
    (F + 2 ^ f * E + 2 ^ (f + e) * s) / 2 ^ (a + 1) % 2 = ((2 ^ f + F) / 2 ^ (a + 1)) % 2 ∧
    (F + 2 ^ f * E + 2 ^ (f + e) * s) / 2 ^ a % 2 = ((2 ^ f + F) % 2 ^ (a + 1)) / 2 ^ a ∧
    (F + 2 ^ f * E + 2 ^ (f + e) * s) % 2 ^ a = (2 ^ f + F) % 2 ^ a ∧
    (F + 2 ^ f * E + 2 ^ (f + e) * s) % 2 ^ (a + 1) = F % 2 ^ (a + 1) := by
  subst hf
  have hh := Nat.two_pow_pos a
  have hP : 2 ^ (a + 1) = 2 * 2 ^ a := Nat.pow_succ'
  have hB : 2 ^ (a + 1 + b) = 2 ^ (a + 1) * 2 ^ b := Nat.pow_add _ _ _
  have hPe : 2 ^ (a + 1 + b + e) = 2 ^ (a + 1) * (2 ^ b * 2 ^ e) := by
    rw [Nat.pow_add, hB, Nat.mul_assoc]
  have hEe : 2 ^ e % 2 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    rw [Nat.pow_succ']; omega
  have hBpar : (2 ^ b * (E + 2 ^ e * s)) % 2 = 2 ^ b % 2 := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      have := hE rfl
      have h2 : (2 ^ e * s) % 2 = 0 := by rw [Nat.mul_mod, hEe]; simp
      simp only [Nat.pow_zero, Nat.one_mul]
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
      rw [Nat.pow_succ']; simp [Nat.mul_assoc, Nat.mul_mod_right]
  generalize 2 ^ (a + 1 + b + e) = Z at hPe
  generalize 2 ^ (a + 1 + b) = G at hB hF ⊢
  generalize hPp : 2 ^ (a + 1) = P at *
  generalize 2 ^ a = h at *
  generalize hBb : 2 ^ b = B at *
  generalize hee : 2 ^ e = Ee at *
  have hPpos : 0 < P := by omega
  have hv : F + G * E + Z * s = F + P * (B * (E + Ee * s)) := by
    rw [hB, hPe]
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [hv]
  have hY : G + F = F + P * B := by rw [hB]; omega
  rw [hY]
  generalize B * (E + Ee * s) = M at hBpar hv ⊢
  have e1 : (F + P * M) / P = F / P + M := Nat.add_mul_div_left F M hPpos
  have e2 : (F + P * B) / P = F / P + B := Nat.add_mul_div_left F B hPpos
  have hPM : P * M = h * (2 * M) := by rw [hP]; ac_rfl
  have hPB : P * B = h * (2 * B) := by rw [hP]; ac_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, e2]; omega
  · have hP2 : P = h * 2 := by omega
    have key : (F % P) / h = F / h % 2 := by rw [hP2]; exact Nat.mod_mul_right_div_self F h 2
    rw [hPM, Nat.add_mul_div_left F (2 * M) hh, Nat.add_mul_mod_self_left F P B, key]
    omega
  · rw [hPM, hPB, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
  · rw [Nat.add_mul_mod_self_left]

/-- Scaling the dropped bits and their number by the same power of two does
not change the rounding decision. -/
theorem roundUp_scale (rm : Floatbv.RM) (neg : Bool) (m0 r' d' t : Nat) (hd : 1 ≤ d') :
    Floatbv.roundUp rm neg m0 (r' * 2 ^ t) (d' + t) = Floatbv.roundUp rm neg m0 r' d' := by
  have hc := Nat.two_pow_pos t
  have hhalf : 2 ^ (d' + t - 1) = 2 ^ (d' - 1) * 2 ^ t := by
    rw [← Nat.pow_add]; congr 1; omega
  have hlt : ∀ x y : Nat, (x * 2 ^ t < y * 2 ^ t) = (x < y) := fun x y =>
    propext ⟨fun h => Nat.lt_of_mul_lt_mul_right h, fun h => Nat.mul_lt_mul_of_pos_right h hc⟩
  have hle : ∀ x y : Nat, (x * 2 ^ t ≤ y * 2 ^ t) = (x ≤ y) := fun x y =>
    propext ⟨fun h => Nat.le_of_mul_le_mul_right h hc, fun h => Nat.mul_le_mul_right _ h⟩
  have heq : ∀ x y : Nat, (x * 2 ^ t = y * 2 ^ t) = (x = y) := fun x y =>
    propext ⟨fun h => Nat.eq_of_mul_eq_mul_right hc h, fun h => by rw [h]⟩
  have hpos : ∀ x : Nat, (0 < x * 2 ^ t) = (0 < x) := fun x =>
    propext ⟨fun h => Nat.pos_of_ne_zero (fun hx => by subst hx; simp at h),
      fun h => Nat.mul_pos h hc⟩
  unfold Floatbv.roundUp
  rw [hhalf]
  cases rm <;> simp only [hlt, hle, heq, hpos, gt_iff_lt, ge_iff_le]

/-- `round_up` against `roundUp`, for the operands `round_to_integral` builds
when `|x| ≥ 1`: `q` is the integer part, `r'` the dropped bits out of
`2^(a+1)`. -/
theorem roundUpB_ge1 (r : Floatbv.RM) (rm : BV) (w : Nat) (hw : 3 ≤ w)
    (hrm : rm = ⟨w, rmCode r⟩) (s : Bool) (q r' a : Nat) (hr' : r' < 2 ^ (a + 1)) :
    roundUpB (RMBits.get rm) s (decide (q % 2 = 1)) (decide (r' / 2 ^ a = 1))
      (decide (r' % 2 ^ a ≠ 0)) = Floatbv.roundUp r s q r' (a + 1) := by
  subst hrm
  obtain ⟨h1, h2, h3, h4, h5⟩ := rmBits_get r w hw
  have hp := Nat.two_pow_pos a
  have hP : 2 ^ (a + 1) = 2 * 2 ^ a := Nat.pow_succ'
  unfold roundUpB
  rw [h1, h3, h4, h5]
  unfold Floatbv.roundUp
  simp only [Nat.add_sub_cancel]
  generalize 2 ^ a = h at *
  have hdiv : r' / h = if h ≤ r' then 1 else 0 := by
    split
    · exact (Nat.div_eq_iff (by omega)).mpr (by constructor <;> omega)
    · exact Nat.div_eq_of_lt (by omega)
  have hmod : r' % h = if h ≤ r' then r' - h else r' := by
    split
    · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    · exact Nat.mod_eq_of_lt (by omega)
  have hqb : (q % 2 == 1) = decide (q % 2 = 1) := Bool.eq_iff_iff.mpr (by simp)
  rw [hdiv, hmod, hqb]
  by_cases hq : q % 2 = 1 <;> by_cases hr : h ≤ r' <;> cases r <;> cases s <;>
    simp [hq, hr] <;> (try (apply Bool.eq_iff_iff.mpr; simp)) <;> omega

end FloatBv
