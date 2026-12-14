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


/-! ### The aligned operand and its sticky bit -/

/-- The smaller operand after `sticky_right_shift` by `d` and or-ing the sticky bit
into bit 0: `(P / 2^d) ||| sticky`. -/
def addSubQ (P d : Nat) : Nat := (P / 2 ^ d) ||| (decide (P % 2 ^ d ≠ 0)).toNat

theorem addSub_or_one (x : Nat) : x ||| 1 = 2 * (x / 2) + 1 := by
  have h1 : (x ||| 1) / 2 = x / 2 := or_small_div x 1 (Nat.le_refl 1)
  have h2 : (x ||| 1) % 2 = 1 := by
    rw [or_small_mod x 1 (Nat.le_refl 1)]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
  omega

theorem addSubQ_exact (P d : Nat) (h : P % 2 ^ d = 0) : addSubQ P d = P / 2 ^ d := by
  unfold addSubQ; simp [h]

theorem addSubQ_lost (P d : Nat) (h : P % 2 ^ d ≠ 0) :
    addSubQ P d % 2 = 1 ∧ P / 2 ^ d ≤ addSubQ P d ∧ addSubQ P d ≤ P / 2 ^ d + 1 := by
  unfold addSubQ
  simp only [h, ne_eq, not_false_eq_true, decide_true, Bool.toNat_true]
  rw [addSub_or_one]
  omega

/-- The window of the sticky bit when the shift is the whole alignment distance. -/
theorem addSub_align_lost (p P2 d : Nat) (hp : p = 2 ^ d) (hl : P2 % 2 ^ d ≠ 0) :
    -(p : Int) < (P2 : Int) - p * addSubQ P2 d ∧ (P2 : Int) - p * addSubQ P2 d < p := by
  obtain ⟨hq1, hq2, hq3⟩ := addSubQ_lost P2 d hl
  have hdm := Nat.div_add_mod P2 (2 ^ d)
  have hlt := Nat.mod_lt P2 (Nat.two_pow_pos d)
  rw [← hp] at hdm hlt hl
  obtain ⟨q, hq⟩ : ∃ q, q = P2 / p := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = P2 % p := ⟨_, rfl⟩
  rw [← hq, ← hr] at hdm
  rw [← hp, ← hq] at hq2 hq3
  rw [← hr] at hl hlt
  have hQ : addSubQ P2 d = q ∨ addSubQ P2 d = q + 1 := by omega
  have e1 : ((p * q : Nat) : Int) = (p : Int) * q := by push_cast; rfl
  rcases hQ with h | h
  · rw [h]
    have : P2 = p * q + r := hdm.symm
    have e : (P2 : Int) = (p : Int) * q + r := by rw [← e1]; exact_mod_cast this
    omega
  · rw [h]
    have : P2 = p * q + r := hdm.symm
    have e : (P2 : Int) = (p : Int) * q + r := by rw [← e1]; exact_mod_cast this
    have e2 : (p : Int) * ((q + 1 : Nat) : Int) = (p : Int) * q + p := by push_cast; rw [Int.mul_add]; omega
    rw [e2]
    omega

/-- The dichotomy of the aligned sum: either it is exact (`T = 2^dt * S`), or `S` is
odd, has at least `f + 3` bits, and `T` is strictly within one unit of it. -/
theorem addSub_align (f FA FB dt d : Nat) (opp : Bool) (hFA : FA < 2 ^ (f + 1))
    (hFB : FB < 2 ^ (f + 1)) (hd : d = dt ∨ (f + 3 ≤ d ∧ d ≤ dt))
    (hid : 0 < dt → 2 ^ f ≤ FA) (Q : Nat) (hQ : Q = addSubQ (FB * 8) d)
    (P1 P2 p S T : Int) (hP1 : P1 = (FA * 8 : Nat)) (hP2 : P2 = (FB * 8 : Nat))
    (hp : p = ((2 ^ dt : Nat) : Int))
    (hS : S = if opp then P1 - Q else P1 + Q)
    (hT : T = if opp then p * P1 - P2 else p * P1 + P2) :
    T = p * S ∨ ((2 ^ (f + 2) : Nat) ≤ S ∧ S % 2 = 1 ∧ p * (S - 1) < T ∧ T < p * (S + 1)) := by
  have hpP := Nat.two_pow_pos dt
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ f := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact Nat.two_pow_pos f
  have e1 : 2 ^ (f + 1) = 2 * a := by rw [ha, Nat.pow_succ']
  have e2 : 2 ^ (f + 2) = 4 * a := by rw [ha, Nat.pow_add]; omega
  have e3 : 2 ^ (f + 3) = 8 * a := by rw [ha, Nat.pow_add]; omega
  have e4 : 2 ^ (f + 4) = 16 * a := by rw [ha, Nat.pow_add]; omega
  rw [e1] at hFA hFB
  rw [e2]
  rw [← ha] at hid
  have hmulS : p * S = (if opp then p * P1 - p * Q else p * P1 + p * Q) := by
    rw [hS]; cases opp <;> simp [Int.mul_sub, Int.mul_add]
  have hpm1 : p * (S - 1) = p * S - p := by rw [Int.mul_sub]; omega
  have hpp1 : p * (S + 1) = p * S + p := by rw [Int.mul_add]; omega
  have hpos : (0 : Int) < p := by rw [hp]; exact_mod_cast hpP
  by_cases hFB0 : FB = 0
  · left
    have hQ0 : Q = 0 := by
      rw [hQ, hFB0]; unfold addSubQ; simp
    rw [hmulS, hT, hP2, hFB0]
    cases opp <;> simp [hQ0]
  · have hP2pos : 0 < FB * 8 := by omega
    by_cases hdd : d = dt
    · -- the whole alignment distance
      by_cases hl : (FB * 8) % 2 ^ d = 0
      · left
        have hQe : Q = FB * 8 / 2 ^ d := by rw [hQ]; exact addSubQ_exact _ _ hl
        have hdiv : 2 ^ d * (FB * 8 / 2 ^ d) = FB * 8 := by
          have := Nat.div_add_mod (FB * 8) (2 ^ d); omega
        have hpd : p = ((2 ^ d : Nat) : Int) := by rw [hp, hdd]
        have e : p * (Q : Int) = P2 := by
          rw [hP2, ← hdiv, hQe, hpd]; push_cast; rfl
        rw [hmulS, hT]
        cases opp <;> simp [e]
      · right
        have hd1 : 4 ≤ d := by
          refine Classical.byContradiction fun hc => ?_
          apply hl
          have h8 : 2 ^ d ∣ 8 := Nat.pow_dvd_pow 2 (by omega : d ≤ 3)
          have : 2 ^ d ∣ FB * 8 := Nat.dvd_trans h8 (Nat.dvd_mul_left 8 FB)
          exact Nat.mod_eq_zero_of_dvd this
        obtain ⟨hw1, hw2⟩ := addSub_align_lost ((2 ^ dt : Nat)) (FB * 8) d (by rw [hdd]) hl
        obtain ⟨hq1, hq2, hq3⟩ := addSubQ_lost (FB * 8) d hl
        rw [← hQ] at hq1 hq2 hq3 hw1 hw2
        have hdt1 : 0 < dt := by omega
        have hFA1 := hid hdt1
        have hP2I : ((FB * 8 : Nat) : Int) = P2 := hP2.symm
        have hpI : (((2 ^ dt : Nat)) : Int) = p := hp.symm
        rw [hP2I, hpI] at hw1 hw2
        -- Q is at most 2^f
        have hQle : Q ≤ a := by
          have h16 : 2 ^ 4 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd1
          have : FB * 8 / 2 ^ d ≤ FB * 8 / 2 ^ 4 := Nat.div_le_div_left h16 (by decide)
          have h2 : FB * 8 / 2 ^ 4 < a := by
            apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
            omega
          omega
        have hP1I : 8 * (a : Int) ≤ P1 := by
          rw [hP1]; have : 8 * a ≤ FA * 8 := by omega
          exact_mod_cast this
        have hP1m : P1 % 2 = 0 := by rw [hP1]; omega
        have hQa : (Q : Int) ≤ a := by exact_mod_cast hQle
        have hQ1 : (Q : Int) % 2 = 1 := by omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hS]; cases opp <;> simp <;> omega
        · rw [hS]; cases opp <;> simp <;> omega
        · rw [hpm1, hmulS, hT]
          cases opp <;> simp <;> omega
        · rw [hpp1, hmulS, hT]
          cases opp <;> simp <;> omega
    · -- clamped
      right
      have hd' : f + 3 ≤ d ∧ d < dt := by omega
      have hdt1 : 0 < dt := by omega
      have hFA1 := hid hdt1
      have h16d : 16 * a ≤ 2 ^ d * 2 := by
        have : 2 ^ (f + 4) ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.pow_succ] at this; omega
      have hQ1 : Q = 1 := by
        have hq : FB * 8 / 2 ^ d < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr (by omega)
        rw [hQ]
        unfold addSubQ
        rcases Nat.lt_or_ge (FB * 8) (2 ^ d) with hlt | hge
        · rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
          simp; omega
        · have : FB * 8 / 2 ^ d = 1 := by
            have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos d)).mpr (by omega : 1 * 2 ^ d ≤ FB * 8)
            omega
          rw [this]
          cases h : decide (FB * 8 % 2 ^ d ≠ 0) <;> simp
      have hpbig : FB * 8 < 2 ^ dt := by
        have : 2 ^ (f + 4) ≤ 2 ^ dt := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hP1I : 8 * (a : Int) ≤ P1 := by
        rw [hP1]; have : 8 * a ≤ FA * 8 := by omega
        exact_mod_cast this
      have hP2I : P2 < p := by rw [hP2, hp]; exact_mod_cast hpbig
      have hP2p : 0 < P2 := by rw [hP2]; exact_mod_cast hP2pos
      have hP1m : P1 % 2 = 0 := by rw [hP1]; omega
      have hQI : (Q : Int) = 1 := by rw [hQ1]; rfl
      have haI : (0 : Int) < a := by exact_mod_cast ha0
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hS, hQI]; cases opp <;> simp <;> omega
      · rw [hS, hQI]; cases opp <;> simp <;> omega
      · rw [hpm1, hmulS, hT, hQI]; cases opp <;> simp <;> omega
      · rw [hpp1, hmulS, hT, hQI]; cases opp <;> simp <;> omega


/-- Rounding the exact magnitude `M0 * 2^kB` (at the unit `2^qmin`) is rounding the aligned
magnitude `Sa`, which is at the unit `2^(qmin + kB + dt - 3)`; `8 * M0 = Sa * 2^dt` or the
sticky window. -/
theorem addSub_chain (rm : RM) (s : Bool) (M0 kB dt Sa : Nat) (hM0 : M0 ≠ 0)
    (h : 8 * M0 = Sa * 2 ^ dt ∨
      (2 ^ (sp.f + 2) ≤ Sa ∧ Sa % 2 = 1 ∧ 2 ^ dt * (Sa - 1) < 8 * M0 ∧ 8 * M0 < 2 ^ dt * (Sa + 1))) :
    roundMag sp rm s (M0 * 2 ^ kB) sp.qmin = roundMag sp rm s Sa (sp.qmin + (kB + dt : Nat) - 3) := by
  have h1 := addSub_scale sp rm s M0 kB (sp.qmin + kB) hM0
  have h2 := addSub_scale sp rm s M0 3 (sp.qmin + kB) hM0
  have e1 : sp.qmin + (kB : Int) - kB = sp.qmin := by omega
  rw [e1] at h1
  rw [h1]
  have e2 : (sp.qmin + (kB : Int)) - ((3 : Nat) : Int) = sp.qmin + ((kB + dt : Nat) : Int) - 3 - dt := by
    push_cast; omega
  rw [e2] at h2
  rw [← h2]
  have e3 : M0 * 2 ^ 3 = 8 * M0 := by rw [Nat.mul_comm]
  rw [e3]
  rcases h with h | ⟨hS, hodd, hlo, hhi⟩
  · have hSa : Sa ≠ 0 := by
      intro hz; rw [hz, Nat.zero_mul] at h
      omega
    rw [h]
    exact addSub_scale sp rm s Sa dt _ hSa
  · have := addSub_window sp rm s (8 * M0) Sa dt
      (sp.qmin + ((kB + dt : Nat) : Int) - 3 - dt) hS hodd hlo hhi
    rw [this]
    congr 1
    omega


/-- The exact sum is `±(2^kB * T0)`, with `T0 = FA * 2^dt ± FB` (as Integers). -/
theorem addSub_val (sA sB : Bool) (u A1 B1 v : Int)
    (hv : v = FVal.signedMag sA (u * A1).toNat + FVal.signedMag sB (u * B1).toNat)
    (hA : 0 ≤ u * A1) (hB : 0 ≤ u * B1) :
    v = if sA then -(u * (if sA != sB then A1 - B1 else A1 + B1))
        else u * (if sA != sB then A1 - B1 else A1 + B1) := by
  have e1 : (((u * A1).toNat : Nat) : Int) = u * A1 := Int.toNat_of_nonneg hA
  have e2 : (((u * B1).toNat : Nat) : Int) = u * B1 := Int.toNat_of_nonneg hB
  unfold FVal.signedMag at hv
  rw [hv]
  cases sA <;> cases sB <;> simp [e1, e2, Int.mul_sub, Int.mul_add] <;> omega

theorem addSub_core (rm : RM) (sA sB : Bool) (FA FB kB dt d : Nat) (hFA : FA < 2 ^ (sp.f + 1))
    (hFB : FB < 2 ^ (sp.f + 1)) (hd : d = dt ∨ (sp.f + 3 ≤ d ∧ d ≤ dt))
    (hid : 0 < dt → 2 ^ sp.f ≤ FA) (Sint v : Int)
    (hS : Sint = if sA != sB then ((FA * 8 : Nat) : Int) - (addSubQ (FB * 8) d : Nat)
      else ((FA * 8 : Nat) : Int) + (addSubQ (FB * 8) d : Nat))
    (hv : v = FVal.signedMag sA (FA * 2 ^ (kB + dt)) + FVal.signedMag sB (FB * 2 ^ kB)) :
    (Sint = 0 ↔ v = 0) ∧
    (v ≠ 0 → decide (v < 0) = (sA != decide (Sint < 0)) ∧
      roundMag sp rm (decide (v < 0)) v.natAbs sp.qmin =
        roundMag sp rm (decide (v < 0)) Sint.natAbs (sp.qmin + ((kB + dt : Nat) : Int) - 3)) := by
  obtain ⟨u, hu⟩ : ∃ u : Int, u = ((2 ^ kB : Nat) : Int) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Int, p = ((2 ^ dt : Nat) : Int) := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ A1 : Int, A1 = ((FA : Nat) : Int) * p := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B1 : Int, B1 = ((FB : Nat) : Int) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact_mod_cast Nat.two_pow_pos kB
  have hp0 : 0 < p := by rw [hp]; exact_mod_cast Nat.two_pow_pos dt
  have hA0 : 0 ≤ A1 := by rw [hA1]; exact Int.mul_nonneg (by omega) (Int.le_of_lt hp0)
  have hB0 : 0 ≤ B1 := by rw [hB1]; omega
  have eNA : ((FA * 2 ^ (kB + dt) : Nat) : Int) = u * A1 := by
    rw [hu, hA1, hp, Nat.pow_add]; push_cast
    rw [Int.mul_left_comm, Int.mul_comm (FA : Int)]
  have eNB : ((FB * 2 ^ kB : Nat) : Int) = u * B1 := by
    rw [hu, hB1]; push_cast; rw [Int.mul_comm]
  have hNA : FA * 2 ^ (kB + dt) = (u * A1).toNat := by
    have : (((u * A1).toNat : Nat) : Int) = u * A1 := Int.toNat_of_nonneg (Int.mul_nonneg (Int.le_of_lt hu0) hA0)
    omega
  have hNB : FB * 2 ^ kB = (u * B1).toNat := by
    have : (((u * B1).toNat : Nat) : Int) = u * B1 := Int.toNat_of_nonneg (Int.mul_nonneg (Int.le_of_lt hu0) hB0)
    omega
  rw [hNA, hNB] at hv
  have hv' := addSub_val sA sB u A1 B1 v hv (Int.mul_nonneg (Int.le_of_lt hu0) hA0)
    (Int.mul_nonneg (Int.le_of_lt hu0) hB0)
  obtain ⟨T0, hT0⟩ : ∃ T0 : Int, T0 = if sA != sB then A1 - B1 else A1 + B1 := ⟨_, rfl⟩
  rw [← hT0] at hv'
  -- the dichotomy
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = addSubQ (FB * 8) d := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Int, T = if sA != sB then p * ((FA * 8 : Nat) : Int) - ((FB * 8 : Nat) : Int)
      else p * ((FA * 8 : Nat) : Int) + ((FB * 8 : Nat) : Int) := ⟨_, rfl⟩
  have hT8 : T = 8 * T0 := by
    have hq : p * ((FA * 8 : Nat) : Int) = 8 * A1 := by
      rw [hA1]; push_cast
      simp only [Int.mul_comm, Int.mul_assoc]
    have hq2 : ((FB * 8 : Nat) : Int) = 8 * B1 := by
      rw [hB1]; push_cast; omega
    rw [hT, hT0, hq, hq2]
    cases (sA != sB) <;> simp <;> omega
  have hdich := addSub_align sp.f FA FB dt d (sA != sB) hFA hFB hd hid Q hQ
    ((FA * 8 : Nat) : Int) ((FB * 8 : Nat) : Int) p Sint T rfl rfl hp
    (by rw [hS, hQ]) hT
  have hpne : p ≠ 0 := by omega
  -- v in terms of T0
  have hvT : v = if sA then -(u * T0) else u * T0 := hv'
  have hvz : v = 0 ↔ T0 = 0 := by
    constructor
    · intro h
      rw [hvT] at h
      have : u * T0 = 0 := by cases sA <;> simp at h <;> omega
      exact (Int.mul_eq_zero.mp this).resolve_left (by omega)
    · intro h; rw [hvT, h]; simp
  have hsign : T0 ≠ 0 → decide (v < 0) = (sA != decide (T0 < 0)) := by
    intro hT0ne
    rw [hvT]
    rcases Int.lt_trichotomy T0 0 with h | h | h
    · have : u * T0 < 0 := Int.mul_neg_of_pos_of_neg hu0 h
      cases sA <;> simp [h, this] <;> omega
    · exact absurd h hT0ne
    · have : 0 < u * T0 := Int.mul_pos hu0 h
      cases sA <;> simp [Int.not_lt.mpr (Int.le_of_lt h), this] <;> omega
  have hvabs : v.natAbs = u.natAbs * T0.natAbs := by
    rw [hvT, ← Int.natAbs_mul]; cases sA <;> simp
  have hu_abs : u.natAbs = 2 ^ kB := by rw [hu]; simp
  have hp_abs : p.natAbs = 2 ^ dt := by rw [hp]; simp
  have hT_abs : T.natAbs = 8 * T0.natAbs := by rw [hT8, Int.natAbs_mul]; rfl
  rcases hdich with hex | ⟨hS1, hS2, hS3, hS4⟩
  · -- exact
    have hSz : Sint = 0 ↔ T0 = 0 := by
      constructor
      · intro h; rw [h, Int.mul_zero] at hex; omega
      · intro h; rw [h] at hT8; rw [hT8] at hex
        have : p * Sint = 0 := by omega
        exact (Int.mul_eq_zero.mp this).resolve_left hpne
    refine ⟨hSz.trans hvz.symm, fun hne => ?_⟩
    have hT0ne : T0 ≠ 0 := fun h => hne (hvz.mpr h)
    have hSne : Sint ≠ 0 := fun h => hT0ne (hSz.mp h)
    have hSsign : decide (Sint < 0) = decide (T0 < 0) := by
      rw [hT8] at hex
      rcases Int.lt_trichotomy Sint 0 with h | h | h
      · have : p * Sint < 0 := Int.mul_neg_of_pos_of_neg hp0 h
        simp [h]; omega
      · exact absurd h hSne
      · have : 0 < p * Sint := Int.mul_pos hp0 h
        simp [Int.not_lt.mpr (Int.le_of_lt h)]; omega
    have hsg : decide (v < 0) = (sA != decide (Sint < 0)) := by rw [hsign hT0ne, hSsign]
    refine ⟨hsg, ?_⟩
    rw [hvabs, hu_abs]
    have hM0 : T0.natAbs ≠ 0 := by omega
    have hrel : 8 * T0.natAbs = Sint.natAbs * 2 ^ dt := by
      rw [← hT_abs, hex, Int.natAbs_mul, hp_abs, Nat.mul_comm]
    rw [Nat.mul_comm (2 ^ kB)]
    exact addSub_chain sp rm (decide (v < 0)) T0.natAbs kB dt Sint.natAbs hM0 (Or.inl hrel)
  · -- window
    have hSpos : 0 < Sint := by
      have : (0 : Int) < ((2 ^ (sp.f + 2) : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos _
      omega
    have hT0pos : 0 < T0 := by
      have h1 : 0 < p * (Sint - 1) := by
        apply Int.mul_pos hp0
        have : (2 : Int) ≤ ((2 ^ (sp.f + 2) : Nat) : Int) := by
          have : 2 ^ 1 ≤ 2 ^ (sp.f + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          exact_mod_cast this
        omega
      omega
    have hT0ne : T0 ≠ 0 := by omega
    have hvne : v ≠ 0 := fun h => hT0ne (hvz.mp h)
    refine ⟨⟨fun h => by omega, fun h => absurd (hvz.mpr (by omega)) hvne⟩, fun hne => ?_⟩
    have hsg : decide (v < 0) = (sA != decide (Sint < 0)) := by
      rw [hsign hT0ne]; simp [Int.not_lt.mpr (Int.le_of_lt hT0pos), Int.not_lt.mpr (Int.le_of_lt hSpos)]
    refine ⟨hsg, ?_⟩
    rw [hvabs, hu_abs]
    obtain ⟨Sa, hSa⟩ : ∃ Sa : Nat, Sint = Sa := ⟨Sint.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    obtain ⟨M0, hM0⟩ : ∃ M0 : Nat, T0 = M0 := ⟨T0.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hM0ne : M0 ≠ 0 := by omega
    have hSaabs : Sint.natAbs = Sa := by rw [hSa]; rfl
    have hM0abs : T0.natAbs = M0 := by rw [hM0]; rfl
    rw [hSaabs, hM0abs]
    have hSa1 : 1 ≤ Sa := by omega
    have hpn : p = ((2 ^ dt : Nat) : Int) := hp
    rw [Nat.mul_comm (2 ^ kB)]
    have := addSub_chain sp rm (decide (v < 0)) M0 kB dt Sa hM0ne (Or.inr ⟨by
      have : ((2 ^ (sp.f + 2) : Nat) : Int) ≤ (Sa : Int) := by rw [← hSa]; exact hS1
      exact_mod_cast this, by omega, ?_, ?_⟩)
    · exact this
    · have : p * ((Sa : Int) - 1) < 8 * (M0 : Int) := by rw [← hSa, ← hM0, ← hT8]; exact hS3
      have e : p * ((Sa : Int) - 1) = ((2 ^ dt * (Sa - 1) : Nat) : Int) := by
        rw [hp]; rw [Int.natCast_mul, Int.ofNat_sub hSa1]; push_cast; rfl
      rw [e] at this
      exact_mod_cast this
    · have : 8 * (M0 : Int) < p * ((Sa : Int) + 1) := by rw [← hSa, ← hM0, ← hT8]; exact hS4
      have e : p * ((Sa : Int) + 1) = ((2 ^ dt * (Sa + 1) : Nat) : Int) := by
        rw [hp]; push_cast; rfl
      rw [e] at this
      exact_mod_cast this

end FloatBv
