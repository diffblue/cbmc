/-
Module: `normalization_shift` of `float_bvt` is a normalization

For a non-zero fraction with its top set bit `b - 1` (`2^(b-1) ≤ v < 2^b`)
the loop of `normalization_shift` shifts it left by `n - b`, the number of
leading zeros, and the exponent delta it accumulates is `n - b`.  A zero
fraction stays zero.
-/

import FloatBv.Proof.RounderBase

namespace FloatBv

open Flattening Floatbv

/-- Setting bit `d` of a multiple of `2^(d+1)` adds `2^d`. -/
theorem or_pow_of_mul (q d : Nat) : 2 ^ (d + 1) * q ||| 2 ^ d = 2 ^ (d + 1) * q + 2 ^ d := by
  have h : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self d)
  rw [← Nat.two_pow_add_eq_or_of_lt h q]

theorem normLoop_w (d : Nat) : ∀ (fr dl : BV),
    (normLoop d fr dl).1.w = fr.w ∧ (normLoop d fr dl).2.w = dl.w := by
  induction d with
  | zero => intro fr dl; exact ⟨rfl, rfl⟩
  | succ d ih =>
    intro fr dl
    simp only [normLoop]
    obtain ⟨h1, h2⟩ := ih (if decide (fr.extractbits (fr.w - 2 ^ d) (2 ^ d) = BV.ofNat (2 ^ d) 0)
      = true then fr.shl (2 ^ d) else fr)
      (dl.bor (((BV.ofBool (decide (fr.extractbits (fr.w - 2 ^ d) (2 ^ d) = BV.ofNat (2 ^ d) 0))).resize
        false dl.w).shl d))
    refine ⟨h1.trans ?_, h2⟩
    split <;> rfl

theorem normLoop_zero (d : Nat) : ∀ (fr dl : BV), fr.v = 0 → (normLoop d fr dl).1.v = 0 := by
  induction d with
  | zero => intro fr dl h; exact h
  | succ d ih =>
    intro fr dl h
    simp only [normLoop]
    apply ih
    split
    · show fr.v * 2 ^ (2 ^ d) % 2 ^ fr.w = 0
      rw [h]; simp
    · exact h

/-- The prefix test of one stage. -/
theorem pz_iff (n D v : Nat) (hD : D ≤ n) (hv : v < 2 ^ n) :
    decide ((BV.mk n v).extractbits ((BV.mk n v).w - D) D = BV.ofNat D 0) = true ↔
      v < 2 ^ (n - D) := by
  simp only [decide_eq_true_eq, BV.extractbits, BV.ofNat, BV.mk.injEq, true_and]
  have h1 : 2 ^ n = 2 ^ (n - D) * 2 ^ D := by rw [← Nat.pow_add]; congr 1; omega
  have hp := Nat.two_pow_pos (n - D)
  have hq : v / 2 ^ (n - D) < 2 ^ D := by
    rw [Nat.div_lt_iff_lt_mul hp]; rw [h1] at hv; rwa [Nat.mul_comm] at hv
  rw [Nat.mod_eq_of_lt hq, Nat.zero_mod]
  rw [Nat.div_eq_zero_iff_lt hp]

theorem ofBool_resize (p : Bool) (w : Nat) (hw : 1 ≤ w) :
    (BV.ofBool p).resize false w = ⟨w, p.toNat⟩ := by
  unfold BV.resize BV.ofBool
  by_cases h : w ≤ 1
  · have : w = 1 := by omega
    subst this
    cases p <;> simp
  · have : ¬ w ≤ 1 := h
    simp [this]

theorem normLoop_spec (n ext : Nat) : ∀ (d : Nat) (fr dl : BV),
    fr.w = n → fr.v < 2 ^ n → dl.w = ext → dl.v < 2 ^ ext → d ≤ ext →
    (d = 0 ∨ 2 ^ (d - 1) ≤ n) → dl.v % 2 ^ d = 0 →
    ∀ b, 1 ≤ b → b ≤ n → 2 ^ (b - 1) ≤ fr.v → fr.v < 2 ^ b → n - b < 2 ^ d →
    (normLoop d fr dl).1 = ⟨n, fr.v * 2 ^ (n - b)⟩ ∧
    (normLoop d fr dl).2 = ⟨ext, dl.v + (n - b)⟩ := by
  intro d
  induction d with
  | zero =>
    intro fr dl hfw hfv hdw hdv hde hdn hdm b hb1 hbn hlo hhi hnb
    obtain ⟨fw, fv⟩ := fr
    obtain ⟨dw, dv⟩ := dl
    simp only [] at hfw hdw
    subst hfw hdw
    have : fw - b = 0 := by simp at hnb; omega
    simp only [normLoop, this, Nat.pow_zero, Nat.mul_one, Nat.add_zero, and_self]
  | succ d ih =>
    intro fr dl hfw hfv hdw hdv hde hdn hdm b hb1 hbn hlo hhi hnb
    obtain ⟨fw, fv⟩ := fr
    obtain ⟨dw, dv⟩ := dl
    simp only [] at hfw hfv hdw hdv hdm hlo hhi
    subst hfw hdw
    have hD : 2 ^ d ≤ fw := by
      rcases hdn with h | h
      · omega
      · simpa using h
    have hpd := Nat.two_pow_pos d
    have hp1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ']
    have hdlt : d < dw := by omega
    have hdD : 2 ^ d < 2 ^ dw := Nat.pow_lt_pow_right (by decide) hdlt
    -- dl is a multiple of 2^(d+1)
    obtain ⟨q, hq⟩ : ∃ q, dv = 2 ^ (d + 1) * q := ⟨dv / 2 ^ (d + 1), by
      have := Nat.div_add_mod dv (2 ^ (d + 1)); rw [hdm] at this; omega⟩
    have hdv2 : dv + 2 ^ d < 2 ^ dw := by
      have h1 : 2 ^ dw = 2 ^ (d + 1) * 2 ^ (dw - (d + 1)) := by
        rw [← Nat.pow_add]; congr 1; omega
      have h2 : q < 2 ^ (dw - (d + 1)) := by
        rw [h1, hq] at hdv
        exact Nat.lt_of_mul_lt_mul_left hdv
      have h3 : (q + 1) * 2 ^ (d + 1) ≤ 2 ^ (d + 1) * 2 ^ (dw - (d + 1)) := by
        rw [Nat.mul_comm (q + 1)]; exact Nat.mul_le_mul_left _ h2
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q] at h3
      omega
    have hpz := pz_iff fw (2 ^ d) fv hD hfv
    have hresz : ∀ p : Bool, (BV.ofBool p).resize false dw = ⟨dw, p.toNat⟩ :=
      fun p => ofBool_resize p _ (by omega)
    have hdl : ∀ p : Bool, (BV.mk dw dv).bor (((BV.mk dw p.toNat)).shl d) =
        ⟨dw, dv + (if p then 2 ^ d else 0)⟩ := by
      intro p
      unfold BV.bor BV.shl
      simp only [BV.mk.injEq, true_and]
      cases p
      · simp
      · simp only [Bool.toNat_true, Nat.one_mul, Nat.mod_eq_of_lt hdD, ite_true]
        rw [hq]; exact or_pow_of_mul q d
    simp only [normLoop]
    rw [hresz]
    by_cases hz : fv < 2 ^ (fw - 2 ^ d)
    · have hz' := hpz.mpr hz
      rw [hz']
      simp only [ite_true]
      have hb2 : b ≤ fw - 2 ^ d := by
        refine Nat.le_of_not_lt fun h => ?_
        have : 2 ^ (fw - 2 ^ d) ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hnb2 : fw - (b + 2 ^ d) < 2 ^ d := by omega
      have hfv2 : fv * 2 ^ (2 ^ d) < 2 ^ fw := by
        have h1 : 2 ^ fw = 2 ^ (fw - 2 ^ d) * 2 ^ (2 ^ d) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [h1]; exact Nat.mul_lt_mul_of_pos_right hz (Nat.two_pow_pos _)
      have hshl : (BV.mk fw fv).shl (2 ^ d) = ⟨fw, fv * 2 ^ (2 ^ d)⟩ := by
        unfold BV.shl; simp only [BV.mk.injEq, true_and]; exact Nat.mod_eq_of_lt hfv2
      rw [hshl, hdl true]
      simp only [ite_true]
      have hlo2 : 2 ^ (b + 2 ^ d - 1) ≤ fv * 2 ^ (2 ^ d) := by
        have : 2 ^ (b + 2 ^ d - 1) = 2 ^ (b - 1) * 2 ^ (2 ^ d) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [this]; exact Nat.mul_le_mul_right _ hlo
      have hhi2 : fv * 2 ^ (2 ^ d) < 2 ^ (b + 2 ^ d) := by
        rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
      have hdm2 : (dv + 2 ^ d) % 2 ^ d = 0 := by
        have : dv + 2 ^ d = 2 ^ d * (2 * q + 1) := by
          rw [hq, hp1, Nat.mul_add, Nat.mul_one]; ac_rfl
        rw [this]; exact Nat.mul_mod_right _ _
      have := ih ⟨fw, fv * 2 ^ (2 ^ d)⟩ ⟨dw, dv + 2 ^ d⟩ rfl hfv2 rfl hdv2 (by omega)
        (by rcases Nat.eq_zero_or_pos d with h | h
            · left; exact h
            · right; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hD)
        hdm2 (b + 2 ^ d) (by omega) (by omega) hlo2 hhi2 hnb2
      obtain ⟨h1, h2⟩ := this
      rw [h1, h2]
      have e1 : fv * 2 ^ (2 ^ d) * 2 ^ (fw - (b + 2 ^ d)) = fv * 2 ^ (fw - b) := by
        rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      rw [e1]
      simp only [BV.mk.injEq, true_and]
      omega
    · have hz' : decide ((BV.mk fw fv).extractbits ((BV.mk fw fv).w - 2 ^ d) (2 ^ d)
          = BV.ofNat (2 ^ d) 0) = false := by
        exact decide_eq_false fun h => hz (hpz.mp (decide_eq_true h))
      rw [hz']
      try simp only [Bool.false_eq_true, ite_false]
      have hb2 : fw - b < 2 ^ d := by
        refine Nat.lt_of_not_le fun h => ?_
        have : 2 ^ b ≤ 2 ^ (fw - 2 ^ d) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [hdl false]
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      have hdm2 : dv % 2 ^ d = 0 := by
        rw [hq, hp1, Nat.mul_assoc, Nat.mul_left_comm]; exact Nat.mul_mod_right _ _
      exact ih ⟨fw, fv⟩ ⟨dw, dv⟩ rfl hfv rfl hdv (by omega)
        (by rcases Nat.eq_zero_or_pos d with h | h
            · left; exact h
            · right; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hD)
        hdm2 b hb1 hbn hlo hhi hb2

theorem addressBitsLoop_ge (size : Nat) : ∀ fuel r x, r ≤ addressBitsLoop size fuel r x := by
  intro fuel
  induction fuel with
  | zero => intro r x; simp [addressBitsLoop]
  | succ fuel ih =>
    intro r x
    simp only [addressBitsLoop]
    by_cases h : x < size
    · simp only [h, ite_true]; have := ih (r + 1) (2 * x); omega
    · simp only [h, ite_false]; omega

theorem addressBitsLoop_min (size : Nat) : ∀ fuel r x, x = 2 ^ r → 1 ≤ r → 2 ^ (r - 1) < size →
    2 ^ (addressBitsLoop size fuel r x - 1) < size := by
  intro fuel
  induction fuel with
  | zero => intro r x _ _ h; simpa [addressBitsLoop] using h
  | succ fuel ih =>
    intro r x hx hr h
    simp only [addressBitsLoop]
    by_cases hlt : x < size
    · simp only [hlt, ite_true]
      refine ih (r + 1) (2 * x) (by rw [Nat.pow_succ', hx]) (by omega) ?_
      rw [Nat.add_sub_cancel, ← hx]; exact hlt
    · simp only [hlt, ite_false]; exact h

theorem addressBits_ge1 (n : Nat) : 1 ≤ addressBits n := addressBitsLoop_ge n n 1 2

theorem addressBits_min (n : Nat) (h : 2 ≤ n) : 2 ^ (addressBits n - 1) < n := by
  unfold addressBits
  exact addressBitsLoop_min n n 1 2 rfl (by omega) (by omega)

/-- `normalization_shift`. -/
theorem normalizationShift_spec (fr ex : BV) (hn : 2 ≤ fr.w) (wf : fr.Wf) (hex1 : 1 ≤ ex.w)
    (hexw : ex.Wf) :
    let ext := max (addressBits fr.w) (ex.w + 1)
    (normalizationShift fr ex).1.w = fr.w ∧ (normalizationShift fr ex).2.w = ext ∧
    (fr.v = 0 → (normalizationShift fr ex).1.v = 0) ∧
    ∀ b, 1 ≤ b → b ≤ fr.w → 2 ^ (b - 1) ≤ fr.v → fr.v < 2 ^ b →
      -(2 ^ (ext - 1) : Int) ≤ ex.toInt - ((fr.w - b : Nat) : Int) →
      (normalizationShift fr ex).1 = ⟨fr.w, fr.v * 2 ^ (fr.w - b)⟩ ∧
      (normalizationShift fr ex).2.toInt = ex.toInt - ((fr.w - b : Nat) : Int) := by
  intro ext
  have hA1 := addressBits_ge1 fr.w
  have hAmin := addressBits_min fr.w hn
  have hAspec := addressBits_spec fr.w
  have hext : addressBits fr.w ≤ ext := Nat.le_max_left _ _
  have hext2 : ex.w + 1 ≤ ext := Nat.le_max_right _ _
  have hdl0 : (BV.ofNat ext 0).w = ext ∧ (BV.ofNat ext 0).v = 0 := by
    unfold BV.ofNat; simp
  have hw := normLoop_w (addressBits fr.w) fr (BV.ofNat ext 0)
  refine ⟨hw.1, ?_, fun h => normLoop_zero _ _ _ h, ?_⟩
  · show (ex.resize true ext |>.sub _).w = ext
    show (ex.resize true ext).w = ext
    exact (resize_toInt ex ext hex1 (by omega) hexw).2.1
  · intro b hb1 hbn hlo hhi hfit
    have hloop := normLoop_spec fr.w ext (addressBits fr.w) fr (BV.ofNat ext 0) rfl wf hdl0.1
      (by rw [hdl0.2]; exact Nat.two_pow_pos _) hext (Or.inr (by omega))
      (by rw [hdl0.2]; simp) b hb1 hbn hlo hhi
      (by have : fr.w - b < fr.w := by omega
          omega)
    obtain ⟨hl1, hl2⟩ := hloop
    obtain ⟨hr1, hr2, hr3⟩ := resize_toInt ex ext hex1 (by omega) hexw
    have hd : (BV.ofNat ext 0).v = 0 := hdl0.2
    refine ⟨?_, ?_⟩
    · unfold normalizationShift; simp only []; rw [hl1]
    · unfold normalizationShift
      simp only []
      rw [hl2]
      obtain ⟨k, hk⟩ : ∃ k, ext = k + 1 := ⟨ext - 1, by omega⟩
      obtain ⟨k0, hk0⟩ : ∃ k0, ex.w = k0 + 1 := ⟨ex.w - 1, by omega⟩
      have hrg := toInt_range k0 ex hk0 hexw
      have hpk : 2 ^ k0 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hI : ((2 ^ k : Nat) : Int) = 2 ^ k := by push_cast; rfl
      have hI0 : ((2 ^ k0 : Nat) : Int) = 2 ^ k0 := by push_cast; rfl
      have hAe : 2 ^ addressBits fr.w ≤ 2 ^ ext := Nat.pow_le_pow_right (by decide) hext
      have hfit' : -(2 ^ k : Int) ≤ ex.toInt - ((fr.w - b : Nat) : Int) := by
        have : ext - 1 = k := by omega
        rw [this] at hfit; exact hfit
      refine (toInt_sub k (ex.resize true ext) ⟨ext, 0 + (fr.w - b)⟩ (by rw [hr2]; exact hk)
        (by rw [hr2]; show 0 + (fr.w - b) < _; omega) _ ?_ hfit' ?_).1
      · rw [hr1]; show _ = _ - ((0 + (fr.w - b) : Nat) : Int); simp
      · rw [← hI0] at hrg; rw [← hI] ; omega

end FloatBv
