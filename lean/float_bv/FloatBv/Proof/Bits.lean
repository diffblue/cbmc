/-
Module: bit-level facts about `Nat` used by the `round_to_integral` proof

`v &&& 2^k`, `v &&& (2^k - 1)` and the complement of a low mask, as
arithmetic on `v / 2^k` and `v % 2^k`.
-/

import FloatBv.Spec.ExprSem

namespace FloatBv

theorem and_pow_eq (v k : Nat) : v &&& 2 ^ k = (v / 2 ^ k % 2) * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_mul_two_pow]
  by_cases h : k = i
  · subst h
    have : (v / 2 ^ k % 2) = (if v.testBit k then 1 else 0) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ k) with h | h <;> simp [h]
    rw [this]
    cases hb : v.testBit k <;> simp_all
  · have : ¬ (k = i) := h
    simp only [this, decide_false, Bool.and_false]
    by_cases hki : k ≤ i
    · have h1 : (v / 2 ^ k % 2) = 0 ∨ (v / 2 ^ k % 2) = 1 := Nat.mod_two_eq_zero_or_one _
      rcases h1 with h1 | h1
      · simp [h1]
      · have hi : 0 < i - k := by omega
        simp [h1]
        intro _
        rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
        simp
        omega
    · simp [hki]

theorem and_pow_ne_zero (v k : Nat) : (v &&& 2 ^ k ≠ 0) ↔ v / 2 ^ k % 2 = 1 := by
  rw [and_pow_eq]
  have hp := Nat.two_pow_pos k
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ k) with h | h <;> simp [h]

/-- Clearing the low `k` bits of a `w`-bit number. -/
theorem and_clear_low (v k w : Nat) (hv : v < 2 ^ w) (hk : k ≤ w) :
    v &&& (2 ^ w - 1 - (2 ^ k - 1)) = v / 2 ^ k * 2 ^ k := by
  have hm : 2 ^ w - 1 - (2 ^ k - 1) = (2 ^ (w - k) - 1) * 2 ^ k := by
    have h1 : 2 ^ w = 2 ^ (w - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
    have h2 := Nat.two_pow_pos k
    have h3 := Nat.two_pow_pos (w - k)
    have h4 : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hk
    rw [Nat.sub_mul, Nat.one_mul, ← h1]
    omega
  rw [hm]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases hik : k ≤ i
  · by_cases hiw : i < w
    · have : i - k < w - k := by omega
      simp [hik, this, Nat.sub_add_cancel hik]
    · have : ¬ (i - k < w - k) := by omega
      have hb : v.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hik, this, Nat.sub_add_cancel hik, hb]
  · simp [hik]

end FloatBv
