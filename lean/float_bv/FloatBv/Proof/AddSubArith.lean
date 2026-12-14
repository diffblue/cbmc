/-
Module: arithmetic of `add_sub`: scaling and the sticky window

Two facts about the scaled magnitude `roundMag` of `Spec/Round.lean`,
independent of any circuit:

* `addSub_scale`: `roundMag` of `M * 2^a` at exponent `X - a` is `roundMag`
  of `M` at `X` (the same number written with a finer unit);
* `addSub_window`: if `S` is odd and has at least `f + 3` bits, and the
  exact magnitude `T * 2^(X)` lies strictly between `(S-1) * 2^(X+d)` and
  `(S+1) * 2^(X+d)`, then rounding `T` at `X` is rounding `S` at `X + d`.
  This is why a sticky bit in the lowest place of an aligned operand
  preserves everything the rounder looks at: `S` is odd, so it is between
  two even numbers and no rounding boundary (a multiple of at least 2)
  separates `S` from the exact value.
-/

import FloatBv.Proof.Rounder

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

theorem addSub_div_odd (S k : Nat) (hS : S % 2 = 1) (hk : 1 ≤ k) :
    (S - 1) / 2 ^ k = S / 2 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have : (S - 1) / 2 = S / 2 := by omega
  rw [this]

theorem addSub_log2_mul_pow (M a : Nat) (hM : M ≠ 0) : Nat.log2 (M * 2 ^ a) = Nat.log2 M + a := by
  have hP := Nat.two_pow_pos a
  have h1 : 2 ^ Nat.log2 M ≤ M := Nat.log2_self_le hM
  have h2 : M < 2 ^ (Nat.log2 M + 1) := Nat.lt_log2_self
  have hMa : M * 2 ^ a ≠ 0 := by
    have : 0 < M := by omega
    exact Nat.ne_of_gt (Nat.mul_pos this hP)
  refine (Nat.log2_eq_iff hMa).mpr ⟨?_, ?_⟩
  · calc 2 ^ (Nat.log2 M + a) = 2 ^ Nat.log2 M * 2 ^ a := Nat.pow_add _ _ _
      _ ≤ M * 2 ^ a := Nat.mul_le_mul_right _ h1
  · calc M * 2 ^ a < 2 ^ (Nat.log2 M + 1) * 2 ^ a := Nat.mul_lt_mul_of_pos_right h2 hP
      _ = 2 ^ (Nat.log2 M + a + 1) := by rw [← Nat.pow_add]; congr 1; omega

/-- `roundMag` does not depend on the unit the exact magnitude is written in. -/
theorem addSub_scale (rm : RM) (s : Bool) (M a : Nat) (X : Int) (hM : M ≠ 0) :
    roundMag sp rm s (M * 2 ^ a) (X - a) = roundMag sp rm s M X := by
  have hP := Nat.two_pow_pos a
  have hMa : M * 2 ^ a ≠ 0 := by
    have : 0 < M := by omega
    exact Nat.ne_of_gt (Nat.mul_pos this hP)
  have hl := addSub_log2_mul_pow M a hM
  unfold roundMag
  simp only [hM, hMa, ite_false, hl]
  unfold FSpec.qmin
  obtain ⟨q, hq⟩ : ∃ q : Int, q = max (1 - (sp.bias : Int) - sp.f)
      (X + ((Nat.log2 M + 1 : Nat) : Int) - ((sp.f + 1 : Nat) : Int)) := ⟨_, rfl⟩
  have hq' : max (1 - (sp.bias : Int) - sp.f)
      (X - a + ((Nat.log2 M + a + 1 : Nat) : Int) - ((sp.f + 1 : Nat) : Int)) = q := by
    rw [hq]; push_cast; congr 1; omega
  rw [hq']
  rw [← hq]
  have hqmin : 1 - (sp.bias : Int) - sp.f ≤ q := by rw [hq]; exact Int.le_max_left _ _
  by_cases h1 : q ≤ X - a
  · have h2 : q ≤ X := by omega
    rw [ite_pos' h1, ite_pos' h2]
    have e : (X - a - (1 - (sp.bias : Int) - sp.f)).toNat + a = (X - (1 - (sp.bias : Int) - sp.f)).toNat := by
      omega
    rw [Nat.mul_assoc, ← Nat.pow_add]
    congr 2
    omega
  · rw [ite_neg' h1]
    by_cases h2 : q ≤ X
    · rw [ite_pos' h2]
      -- the dropped bits of `M * 2^a` are all zero
      have hd : ((q - (X - a)).toNat) = a - (X - q).toNat := by omega
      obtain ⟨d', hd'⟩ : ∃ d', d' = (X - q).toNat := ⟨_, rfl⟩
      have hd1 : 1 ≤ (q - (X - a)).toNat := by omega
      have hda : d' ≤ a := by omega
      have e1 := exact_inc M a ((q - (X - a)).toNat) (by omega)
      have e2 : (M * 2 ^ a) / 2 ^ ((q - (X - a)).toNat) = M * 2 ^ (X - q).toNat := by
        rw [e1.1]; congr 2; omega
      have hz : roundUp rm s (M * 2 ^ a / 2 ^ (q - (X - a)).toNat)
          (M * 2 ^ a % 2 ^ (q - (X - a)).toNat) (q - (X - a)).toNat = false := by
        rw [e1.2]; exact roundUp_zero rm s _ _ hd1
      rw [hz, e2, Bool.toNat_false, Nat.add_zero, Nat.mul_assoc, ← Nat.pow_add]
      congr 2
      omega
    · rw [ite_neg' h2]
      have hd : ((q - (X - a)).toNat) = (q - X).toNat + a := by omega
      have hd1 : 1 ≤ (q - X).toNat := by omega
      rw [hd]
      have hs := scale_inc rm s M a (q - X).toNat hd1
      have e1 : M * 2 ^ a / 2 ^ ((q - X).toNat + a) = M / 2 ^ (q - X).toNat := by
        rw [Nat.pow_add, Nat.mul_div_mul_right _ _ hP]
      rw [hs, e1]


theorem addSub_two_dvd (k : Nat) (hk : 1 ≤ k) : 2 ∣ 2 ^ k :=
  ⟨2 ^ (k - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩

/-- `T / 2^d` is `S - 1` or `S` when `T` is strictly between `(S-1) 2^d` and `(S+1) 2^d`. -/
theorem addSub_window_div (T S d : Nat) (_hS : 1 ≤ S) (hlo : 2 ^ d * (S - 1) < T)
    (hhi : T < 2 ^ d * (S + 1)) : S - 1 ≤ T / 2 ^ d ∧ T / 2 ^ d ≤ S := by
  have hP := Nat.two_pow_pos d
  constructor
  · apply (Nat.le_div_iff_mul_le hP).mpr
    rw [Nat.mul_comm]; omega
  · have : T / 2 ^ d < S + 1 := (Nat.div_lt_iff_lt_mul hP).mpr (by rw [Nat.mul_comm]; omega)
    omega

/-- The window transports quotients by `2^(d+k)`, `k ≥ 1`, and no multiple of `2^(d+k)`
is in it. -/
theorem addSub_window_quot (T S d k : Nat) (hodd : S % 2 = 1) (hk : 1 ≤ k)
    (hlo : 2 ^ d * (S - 1) < T) (hhi : T < 2 ^ d * (S + 1)) :
    T / 2 ^ (d + k) = S / 2 ^ k := by
  have hS : 1 ≤ S := by omega
  obtain ⟨h1, h2⟩ := addSub_window_div T S d hS hlo hhi
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  have : T / 2 ^ d = S - 1 ∨ T / 2 ^ d = S := by omega
  rcases this with h | h
  · rw [h]; exact addSub_div_odd S k hodd hk
  · rw [h]

theorem addSub_window_sticky (T S d k : Nat) (hodd : S % 2 = 1) (hk : 1 ≤ k)
    (hlo : 2 ^ d * (S - 1) < T) (hhi : T < 2 ^ d * (S + 1)) :
    T % 2 ^ (d + k) ≠ 0 := by
  intro h
  have hS : 1 ≤ S := by omega
  obtain ⟨h1, h2⟩ := addSub_window_div T S d hS hlo hhi
  have hP := Nat.two_pow_pos d
  have hdvd : 2 ^ (d + k) ∣ T := Nat.dvd_of_mod_eq_zero h
  have hd1 : 2 ^ d ∣ T := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd
  obtain ⟨c, hc⟩ := hd1
  have hcd : T / 2 ^ d = c := by rw [hc]; exact Nat.mul_div_cancel_left _ hP
  have hcS : c = S := by
    rw [hcd] at h1 h2
    rcases Nat.lt_or_ge (S - 1) c with h3 | h3
    · omega
    · exfalso
      have : T ≤ 2 ^ d * (S - 1) := by rw [hc]; exact Nat.mul_le_mul_left _ (by omega)
      omega
  subst hcS
  rw [Nat.pow_add] at hdvd
  rw [hc] at hdvd
  have := Nat.dvd_of_mul_dvd_mul_left hP hdvd
  have h2k : 2 ∣ 2 ^ k := addSub_two_dvd _ (by omega)
  have := Nat.dvd_trans h2k this
  omega

/-- The sticky window: rounding `T` at `X` is rounding `S` at `X + d`. -/
theorem addSub_window (rm : RM) (s : Bool) (T S d : Nat) (X : Int)
    (hS : 2 ^ (sp.f + 2) ≤ S) (hodd : S % 2 = 1)
    (hlo : 2 ^ d * (S - 1) < T) (hhi : T < 2 ^ d * (S + 1)) :
    roundMag sp rm s T X = roundMag sp rm s S (X + d) := by
  have hP := Nat.two_pow_pos d
  have hPf := Nat.two_pow_pos (sp.f + 2)
  have hS0 : S ≠ 0 := by omega
  have hlS : sp.f + 2 ≤ Nat.log2 S := (Nat.le_log2 hS0).mpr hS
  have h1 : 2 ^ Nat.log2 S ≤ S := Nat.log2_self_le hS0
  have h2 : S < 2 ^ (Nat.log2 S + 1) := Nat.lt_log2_self
  have hev : 2 ^ Nat.log2 S % 2 = 0 := by
    obtain ⟨j, hj⟩ : ∃ j, Nat.log2 S = j + 1 := ⟨Nat.log2 S - 1, by omega⟩
    rw [hj, Nat.pow_succ']; omega
  have h3 : 2 ^ Nat.log2 S ≤ S - 1 := by omega
  have hT0 : T ≠ 0 := by
    have : 0 < 2 ^ d * (S - 1) := Nat.mul_pos hP (by omega)
    omega
  have hlT : Nat.log2 T = Nat.log2 S + d := by
    refine (Nat.log2_eq_iff hT0).mpr ⟨?_, ?_⟩
    · calc 2 ^ (Nat.log2 S + d) = 2 ^ d * 2 ^ Nat.log2 S := by rw [Nat.pow_add, Nat.mul_comm]
        _ ≤ 2 ^ d * (S - 1) := Nat.mul_le_mul_left _ h3
        _ ≤ T := Nat.le_of_lt hlo
    · calc T < 2 ^ d * (S + 1) := hhi
        _ ≤ 2 ^ d * 2 ^ (Nat.log2 S + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ (Nat.log2 S + d + 1) := by
            rw [← Nat.pow_add]; congr 1; omega
  unfold roundMag
  simp only [hS0, hT0, ite_false, hlT]
  obtain ⟨q, hq⟩ : ∃ q : Int, q = max sp.qmin
      (X + d + ((Nat.log2 S + 1 : Nat) : Int) - ((sp.f + 1 : Nat) : Int)) := ⟨_, rfl⟩
  have hq1 : max sp.qmin (X + ((Nat.log2 S + d + 1 : Nat) : Int) - ((sp.f + 1 : Nat) : Int)) = q := by
    rw [hq]; push_cast; congr 1; omega
  rw [hq1]
  have hq2 : max sp.qmin (X + d + ((Nat.log2 S + 1 : Nat) : Int) - ((sp.f + 1 : Nat) : Int)) = q := hq.symm
  simp only [hq2]
  have hqge : X + d + ((Nat.log2 S + 1 : Nat) : Int) - ((sp.f + 1 : Nat) : Int) ≤ q := by
    rw [hq]; exact Int.le_max_right _ _
  have hn1 : ¬ q ≤ X := by push_cast at hqge; omega
  have hn2 : ¬ q ≤ X + d := by push_cast at hqge; omega
  rw [ite_neg' hn1, ite_neg' hn2]
  obtain ⟨k, hk⟩ : ∃ k, k = (q - (X + d)).toNat := ⟨_, rfl⟩
  have hk2 : 2 ≤ k := by push_cast at hqge; omega
  have hkT : (q - X).toNat = d + k := by omega
  rw [hkT, ← hk]
  have hm0 := addSub_window_quot T S d k hodd (by omega) hlo hhi
  have hst := addSub_window_sticky T S d k hodd (by omega) hlo hhi
  have hst' := addSub_window_sticky T S d (k - 1) hodd (by omega) hlo hhi
  have hbit : T / 2 ^ (d + k - 1) % 2 = S / 2 ^ (k - 1) % 2 := by
    have := addSub_window_quot T S d (k - 1) hodd (by omega) hlo hhi
    rw [show d + k - 1 = d + (k - 1) by omega, this]
  have hSst : S % 2 ^ (k - 1) ≠ 0 := by
    intro h
    have : 2 ∣ 2 ^ (k - 1) := addSub_two_dvd _ (by omega)
    have := Nat.dvd_trans this (Nat.dvd_of_mod_eq_zero h)
    omega
  rw [roundUp_bits rm s _ T (d + k) (by omega), roundUp_bits rm s _ S k (by omega), hm0, hbit]
  rw [show d + k - 1 = d + (k - 1) by omega]
  simp only [hst', hSst, ne_eq, not_false_eq_true]

end FloatBv
