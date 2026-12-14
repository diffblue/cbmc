/-
Module: `sticky_right_shift` and `denormalization_shift` of `float_bvt`

`sticky_right_shift(op, dist)` shifts right by the number `dist` spells and
reports whether a set bit was shifted out.  `denormalization_shift`
shifts a fraction whose exponent is below `1 - bias` right by the
difference, and ORs the sticky bit into bit 0.
-/

import FloatBv.Proof.RounderNorm

namespace FloatBv

open Flattening Floatbv

theorem T_split (X k j : Nat) :
    (X % 2 ^ (k + 1)) * 2 ^ j = (X % 2) * 2 ^ j + ((X / 2) % 2 ^ k) * 2 ^ (j + 1) := by
  have e : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ']
  have e2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ']
  rw [e, Nat.mod_mul, Nat.add_mul, e2]
  ac_rfl

/-- Dropping `a + b` low bits is dropping `a` then `b`, and a nonzero remainder
is a nonzero remainder of either. -/
theorem div_mod_split (v a b : Nat) :
    v / 2 ^ (a + b) = v / 2 ^ a / 2 ^ b ∧
    (decide (v % 2 ^ (a + b) ≠ 0) = (decide (v % 2 ^ a ≠ 0) || decide (v / 2 ^ a % 2 ^ b ≠ 0))) := by
  have hpa := Nat.two_pow_pos a
  refine ⟨by rw [Nat.pow_add, ← Nat.div_div_eq_div_mul], ?_⟩
  rw [Nat.pow_add, Nat.mod_mul]
  have h1 := Nat.mod_lt v hpa
  rcases Nat.eq_zero_or_pos (v % 2 ^ a) with h | h
  · rw [h]
    simp only [Nat.zero_add]
    rcases Nat.eq_zero_or_pos (v / 2 ^ a % 2 ^ b) with h' | h'
    · simp [h']
    · have : 2 ^ a * (v / 2 ^ a % 2 ^ b) ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hpa h')
      simp [this, Nat.pos_iff_ne_zero.mp h']
  · have : v % 2 ^ a + 2 ^ a * (v / 2 ^ a % 2 ^ b) ≠ 0 := by omega
    simp [Nat.pos_iff_ne_zero.mp h]

theorem stickyLoop_spec (dist : BV) : ∀ (k j X : Nat) (r : BV) (st : Bool), X = dist.v / 2 ^ j → r.Wf →
    (stickyLoop dist k j r st).1 = ⟨r.w, r.v / 2 ^ ((X % 2 ^ k) * 2 ^ j)⟩ ∧
    (stickyLoop dist k j r st).2 =
      (st || decide (r.v % 2 ^ ((X % 2 ^ k) * 2 ^ j) ≠ 0)) := by
  intro k
  induction k with
  | zero =>
    intro j X r st _ _
    simp [stickyLoop, Nat.mod_one]
  | succ k ih =>
    intro j X r st hX wf
    obtain ⟨rw, rv⟩ := r
    have hwf : rv < 2 ^ rw := wf
    have hdj : (dist.extractbit j) = decide (X % 2 = 1) := by
      unfold BV.extractbit
      rw [hX]; exact beq_one_eq_decide _
    have hX2 : X / 2 = dist.v / 2 ^ (j + 1) := by
      rw [hX, Nat.pow_succ, Nat.div_div_eq_div_mul]
    have hP := Nat.two_pow_pos j
    simp only [stickyLoop]
    have hlost : (if 2 ^ j ≤ rw then (BV.mk rw rv).extractbits 0 (2 ^ j) else BV.mk rw rv).v =
        rv % 2 ^ (2 ^ j) := by
      by_cases hd : 2 ^ j ≤ rw
      · simp only [hd, ite_true, BV.extractbits, Nat.pow_zero, Nat.div_one]
      · simp only [hd, ite_false]
        have : rw < 2 ^ j := by omega
        have h2 : rv < 2 ^ (2 ^ j) :=
          Nat.lt_of_lt_of_le hwf (Nat.pow_le_pow_right (by decide) (by omega))
        exact (Nat.mod_eq_of_lt h2).symm
    rw [T_split]
    have hbit : X % 2 = 0 ∨ X % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases hbit with hb | hb
    · have hdb : dist.extractbit j = false := by rw [hdj]; simp [hb]
      simp only [hdb, Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false]
      have := ih (j + 1) (X / 2) ⟨rw, rv⟩ st hX2 wf
      rw [hb, Nat.zero_mul, Nat.zero_add]
      exact this
    · have hdb : dist.extractbit j = true := by rw [hdj]; simp [hb]
      simp only [hdb, Bool.true_and, ite_true]
      have hwf2 : (BV.mk rw (rv / 2 ^ (2 ^ j))).Wf := by
        show rv / 2 ^ (2 ^ j) < 2 ^ rw
        exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hwf
      have := ih (j + 1) (X / 2) ⟨rw, rv / 2 ^ (2 ^ j)⟩
        ((decide (rv % 2 ^ (2 ^ j) ≠ 0) || st)) hX2 hwf2
      rw [hlost]
      have hlsh : (BV.mk rw rv).lshr (2 ^ j) = ⟨rw, rv / 2 ^ (2 ^ j)⟩ := rfl
      rw [hlsh]
      obtain ⟨h1, h2⟩ := this
      rw [hb, Nat.one_mul]
      obtain ⟨d1, d2⟩ := div_mod_split rv (2 ^ j) ((X / 2 % 2 ^ k) * 2 ^ (j + 1))
      refine ⟨?_, ?_⟩
      · rw [h1]; simp only [BV.mk.injEq, true_and]; rw [d1]
      · rw [h2, d2]
        cases hs : st <;> cases hl : decide (rv % 2 ^ 2 ^ j ≠ 0) <;>
          cases hm : decide (rv / 2 ^ 2 ^ j % 2 ^ (X / 2 % 2 ^ k * 2 ^ (j + 1)) ≠ 0) <;> simp

variable (sp : FSpec)

theorem bias_ge1 : 1 ≤ sp.bias := by
  have := sp.he
  have : 2 ^ 1 ≤ 2 ^ (sp.e - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold FSpec.bias; omega

theorem bias_lt_pow (k : Nat) (h : sp.e ≤ k) : (sp.bias : Int) < ((2 ^ k : Nat) : Int) := by
  have := sp.he
  have h1 : 2 ^ (sp.e - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ 1 ≤ 2 ^ (sp.e - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have : sp.bias = 2 ^ (sp.e - 1) - 1 := rfl
  omega

/-- The shift distance `(1 - bias) - exponent` of `denormalization_shift`. -/
theorem denormDistance_spec (ex : BV) (hex1 : 1 ≤ ex.w) (hexe : sp.e ≤ ex.w) (hexwf : ex.Wf) :
    let ex1 := ex.resize true (ex.w + 1)
    let dist := (BV.ofInt ex1.w (1 - (sp.bias : Int))).sub ex1
    ex1.toInt = ex.toInt ∧ ex1.w = ex.w + 1 ∧ ex1.Wf ∧ dist.w = ex.w + 1 ∧ dist.Wf ∧
    dist.toInt = 1 - (sp.bias : Int) - ex.toInt := by
  intro ex1 dist
  obtain ⟨h1, h2, h3⟩ := resize_toInt ex (ex.w + 1) hex1 (by omega) hexwf
  obtain ⟨k0, hk0⟩ : ∃ k0, ex.w = k0 + 1 := ⟨ex.w - 1, by omega⟩
  have hrg := toInt_range k0 ex hk0 hexwf
  have hb1 := bias_ge1 sp
  have hbe : sp.bias + 1 = 2 ^ (sp.e - 1) := by
    have := sp.he
    have : 2 ^ 1 ≤ 2 ^ (sp.e - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold FSpec.bias; omega
  have hpk : 2 ^ (sp.e - 1) ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide) (by omega)
  have hI0 : ((2 ^ k0 : Nat) : Int) = 2 ^ k0 := by push_cast; rfl
  have hI1 : ((2 ^ (k0 + 1) : Nat) : Int) = 2 * 2 ^ k0 := by
    rw [Nat.pow_succ']; push_cast; rfl
  have hw1 : ex1.w = ex.w + 1 := h2
  have hwk : ex1.w = k0 + 1 + 1 := by omega
  have hoi : (BV.ofInt ex1.w (1 - (sp.bias : Int))).toInt = 1 - (sp.bias : Int) := by
    rw [hw1, hk0]
    apply toInt_ofInt
    · omega
    · omega
  have hdw : dist.w = ex.w + 1 := by
    show (BV.ofInt ex1.w (1 - (sp.bias : Int))).w = _
    exact hw1
  refine ⟨h1, h2, h3, hdw, ?_, ?_⟩
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · have := toInt_sub' (k0 + 1) (BV.ofInt ex1.w (1 - (sp.bias : Int))) ex1 hwk
      (1 - (sp.bias : Int) - ex.toInt) (by rw [hoi, h1]) rfl h3 (by omega) (by omega)
    exact this.1

theorem toInt_pos_iff (a : BV) (wf : a.Wf) :
    (!a.isNeg && decide (a ≠ BV.ofNat a.w 0)) = decide (0 < a.toInt) := by
  have hn := isNeg_iff a wf
  have hz : (a ≠ BV.ofNat a.w 0) ↔ a.v ≠ 0 := by
    obtain ⟨w, v⟩ := a
    unfold BV.ofNat
    simp only [BV.mk.injEq, true_and, Nat.zero_mod, ne_eq]
  by_cases h : a.isNeg = true
  · have := hn.mp h
    simp [h]; omega
  · have h' : a.isNeg = false := by simpa using h
    have := toInt_nonneg a h'
    have h2 : ¬ a.toInt < 0 := fun hh => h (hn.mpr hh)
    simp only [h', Bool.not_false, Bool.true_and, decide_eq_decide, hz]
    omega

theorem denormalizationShift_spec (fr ex : BV) (hfw : 1 ≤ fr.w) (wf : fr.Wf) (hex1 : 1 ≤ ex.w)
    (hexe : sp.e ≤ ex.w) (hexwf : ex.Wf) :
    let pad := if fr.w < sp.f + 3 then sp.f + 3 - fr.w else 0
    let W := fr.w + pad
    let A := fr.v * 2 ^ pad
    (denormalizationShift sp fr ex).1.w = W ∧ (denormalizationShift sp fr ex).2.w = ex.w + 1 ∧
    (denormalizationShift sp fr ex).2.Wf ∧
    (1 - (sp.bias : Int) ≤ ex.toInt →
      (denormalizationShift sp fr ex).1 = ⟨W, A⟩ ∧
      (denormalizationShift sp fr ex).2.toInt = ex.toInt) ∧
    (ex.toInt < 1 - (sp.bias : Int) → ∀ D : Nat, (D : Int) = 1 - sp.bias - ex.toInt →
      (denormalizationShift sp fr ex).1 =
        ⟨W, (A / 2 ^ D) ||| (if A % 2 ^ D = 0 then 0 else 1)⟩ ∧
      (denormalizationShift sp fr ex).2.toInt = -(sp.bias : Int)) := by
  intro pad W A
  obtain ⟨he1, he2, he3, hd1, hd2, hd3⟩ := denormDistance_spec sp ex hex1 hexe hexwf
  have hfr1 : (if fr.w < sp.f + 3 then fr.concat (BV.ofNat (sp.f + 3 - fr.w) 0) else fr) =
      ⟨W, A⟩ := by
    by_cases h : fr.w < sp.f + 3
    · simp only [h, ite_true]
      show BV.mk _ _ = _
      simp only [BV.ofNat, BV.mk.injEq, Nat.zero_mod, Nat.add_zero]
      constructor
      · show _ = fr.w + pad
        simp [pad, h]
      · simp [A, pad, h]
    · have : pad = 0 := by simp [pad, h]
      simp only [h, ite_false, A, W, this, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  have hA : A < 2 ^ W := by
    show fr.v * 2 ^ pad < 2 ^ (fr.w + pad)
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right wf (Nat.two_pow_pos _)
  have hWpos : 1 ≤ W := by show 1 ≤ fr.w + pad; omega
  unfold denormalizationShift
  simp only []
  rw [hfr1]
  generalize hdist : (BV.ofInt (BV.resize true ex (ex.w + 1)).w (1 - (sp.bias : Int))).sub
    (BV.resize true ex (ex.w + 1)) = dist at *
  generalize hex1' : BV.resize true ex (ex.w + 1) = ex1 at *
  have hS : stickyRightShift ⟨W, A⟩ dist = (⟨W, A / 2 ^ dist.v⟩, decide (A % 2 ^ dist.v ≠ 0)) := by
    have hst := stickyLoop_spec dist dist.w 0 dist.v ⟨W, A⟩ false (by simp) hA
    have hdv : dist.v < 2 ^ dist.w := hd2
    simp only [Nat.mod_eq_of_lt hdv, Nat.pow_zero, Nat.mul_one, Bool.false_or] at hst
    exact Prod.ext hst.1 hst.2
  rw [hS]
  have hden := toInt_pos_iff dist hd2
  rw [hden]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : 0 < dist.toInt
    · simp only [h, decide_true, ite_true]; try rfl
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]; try rfl
  · by_cases h : 0 < dist.toInt
    · simp only [h, decide_true, ite_true]; exact he2
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]; exact he2
  · by_cases h : 0 < dist.toInt
    · simp only [h, decide_true, ite_true]; exact BV.wf_ofInt _ _
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]; exact he3
  · intro hE
    have h : ¬ 0 < dist.toInt := by omega
    simp only [h, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨trivial, he1⟩
  · intro hE D hD
    have h : 0 < dist.toInt := by omega
    simp only [h, decide_true, ite_true]
    have hnn : dist.isNeg = false := by
      have := isNeg_iff dist hd2
      by_cases hh : dist.isNeg = true
      · exact absurd (this.mp hh) (by omega)
      · simpa using hh
    have hdv : (dist.v : Int) = dist.toInt := (toInt_nonneg dist hnn).symm
    have hDv : dist.v = D := by omega
    rw [hDv]
    refine ⟨?_, ?_⟩
    · show (BV.mk W (A / 2 ^ D)).bor (BV.resize false (BV.ofBool (decide (A % 2 ^ D ≠ 0)))
        (BV.mk W (A / 2 ^ D)).w) = _
      rw [show (BV.mk W (A / 2 ^ D)).w = W from rfl, ofBool_resize _ _ hWpos]
      unfold BV.bor
      simp only [BV.mk.injEq, true_and]
      by_cases hz : A % 2 ^ D = 0 <;> simp [hz]
    · have hw : ex1.w = ex.w + 1 := he2
      have hb := bias_lt_pow sp ex.w hexe
      have hI : ((2 ^ ex.w : Nat) : Int) = 2 ^ ex.w := by push_cast; rfl
      rw [hw]
      apply toInt_ofInt
      · omega
      · have := bias_ge1 sp
        omega

end FloatBv
