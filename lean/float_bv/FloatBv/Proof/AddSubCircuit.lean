/-
Module: the stages of `add_sub` of `float_bvt`

`subtract_exponents`, `limit_distance`, the distance of the alignment shift,
the shifted and stickied smaller operand, and the sum or difference of the
aligned magnitudes, each as arithmetic on numbers.  The arithmetic of the
whole (`Proof/AddSubArith.lean`) and the flags are put together in
`Proof/AddSub.lean`.
-/

import FloatBv.Impl.AddSub
import FloatBv.Proof.AddSubArith

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

/-- `subtract_exponents` is the difference of the signed exponents, in one more bit. -/
theorem addSub_subtractExponents (e1 e2 : BV) (hw1 : e1.w = sp.e) (hw2 : e2.w = sp.e)
    (wf1 : e1.Wf) (wf2 : e2.Wf) :
    (subtractExponents e1 e2).w = sp.e + 1 ∧ (subtractExponents e1 e2).Wf ∧
    (subtractExponents e1 e2).toInt = e1.toInt - e2.toInt := by
  have he := sp.he
  obtain ⟨k0, hk0⟩ : ∃ k0, sp.e = k0 + 1 := ⟨sp.e - 1, by omega⟩
  obtain ⟨a1, a2, a3⟩ := resize_toInt e1 (e1.w + 1) (by omega) (by omega) wf1
  obtain ⟨b1, b2, b3⟩ := resize_toInt e2 (e2.w + 1) (by omega) (by omega) wf2
  have r1 := toInt_range k0 e1 (by omega) wf1
  have r2 := toInt_range k0 e2 (by omega) wf2
  have hI : (2 : Int) ^ (k0 + 1) = 2 * 2 ^ k0 := by rw [Int.pow_succ]; omega
  have := toInt_sub' (k0 + 1) (e1.resize true (e1.w + 1)) (e2.resize true (e2.w + 1))
    (by omega) (e1.toInt - e2.toInt) (by rw [a1, b1]) (by omega) b3 (by omega) (by omega)
  unfold subtractExponents
  refine ⟨?_, sub_wf _ _, this.1⟩
  show (e1.resize true (e1.w + 1)).w = _
  omega

/-- The value of `abs` of a signed pattern that is not the most negative one. -/
theorem addSub_abs_v (a : BV) (wf : a.Wf) :
    a.abs.v = a.toInt.natAbs ∧ a.abs.w = a.w := by
  unfold BV.abs
  by_cases hn : a.isNeg = true
  · simp only [hn, ite_true]
    have hneg := (isNeg_iff a wf).mp hn
    have hti : a.toInt = (a.v : Int) - ((2 ^ a.w : Nat) : Int) := by
      unfold BV.toInt; simp [hn]
    have hwf : a.v < 2 ^ a.w := wf
    unfold BV.neg
    simp only [and_true]
    have hv0 : 0 < a.v := by
      have : (a.v : Int) = a.toInt + ((2 ^ a.w : Nat) : Int) := by omega
      have h2 : 0 < 2 ^ (a.w - 1) := Nat.two_pow_pos _
      have hh : 2 ^ (a.w - 1) ≤ a.v := by
        unfold BV.isNeg at hn
        simp only [decide_eq_true_eq] at hn
        exact hn.2
      omega
    rw [Nat.mod_eq_of_lt hwf]
    have : (2 ^ a.w - a.v) % 2 ^ a.w = 2 ^ a.w - a.v := Nat.mod_eq_of_lt (by omega)
    rw [this]
    omega
  · have hn' : a.isNeg = false := by simpa using hn
    simp only [hn', Bool.false_eq_true, ite_false]
    rw [toInt_nonneg a hn']
    exact ⟨by omega, trivial⟩

/-- `limit_distance`. -/
theorem addSub_limit (dist : BV) (limit : Nat) (wf : dist.Wf) :
    (limitDistance dist limit).v =
      (if dist.v < 2 ^ addressBits limit then dist.v else 2 ^ addressBits limit - 1) ∧
    (limitDistance dist limit).Wf := by
  unfold limitDistance
  generalize addressBits limit = nb
  have hP := Nat.two_pow_pos nb
  by_cases h : dist.w ≤ nb
  · rw [ite_pos' h]
    have : dist.v < 2 ^ nb := Nat.lt_of_lt_of_le wf (Nat.pow_le_pow_right (by decide) h)
    rw [ite_pos' this]
    exact ⟨rfl, wf⟩
  · rw [ite_neg' h]
    have hwf : dist.v < 2 ^ dist.w := wf
    have hsplit : 2 ^ dist.w = 2 ^ nb * 2 ^ (dist.w - nb) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hq : dist.v / 2 ^ nb < 2 ^ (dist.w - nb) :=
      (Nat.div_lt_iff_lt_mul hP).mpr (by rw [Nat.mul_comm]; omega)
    have hup : (dist.extractbits nb (dist.w - nb) = BV.ofNat (dist.extractbits nb (dist.w - nb)).w 0) ↔
        dist.v < 2 ^ nb := by
      unfold BV.extractbits BV.ofNat
      simp only [BV.mk.injEq, true_and, Nat.zero_mod]
      rw [Nat.mod_eq_of_lt hq, Nat.div_eq_zero_iff]
      constructor
      · intro h; rcases h with h | h
        · omega
        · exact h
      · intro h; exact Or.inr h
    by_cases hlt : dist.v < 2 ^ nb
    · rw [ite_pos' (hup.mpr hlt), ite_pos' hlt]
      unfold BV.extractbits BV.Wf
      simp only [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hlt]
      exact ⟨trivial, hlt⟩
    · rw [ite_neg' (fun h => hlt (hup.mp h)), ite_neg' hlt]
      refine ⟨rfl, ?_⟩
      unfold BV.Wf; simp only []; omega

/-- The exponent difference and the clamped distance of the alignment: the distance is the
absolute difference, or `2^nb - 1 ≥ f + 3` below it. -/
theorem addSub_distance (e1 e2 : BV) (hw1 : e1.w = sp.e) (hw2 : e2.w = sp.e)
    (wf1 : e1.Wf) (wf2 : e2.Wf)
    (hlim : sp.f + 3 < 2 ^ addressBits (sp.f + 3) ∨ sp.e ≤ addressBits (sp.f + 3)) :
    (subtractExponents e1 e2).sign = decide (e1.toInt < e2.toInt) ∧
    (limitDistance ((subtractExponents e1 e2).abs.resize true sp.e) (sp.f + 3)).Wf ∧
    ∃ dt d : Nat, (dt : Int) = (e1.toInt - e2.toInt).natAbs ∧
      (limitDistance ((subtractExponents e1 e2).abs.resize true sp.e) (sp.f + 3)).v = d ∧
      (d = dt ∨ (sp.f + 3 ≤ d ∧ d ≤ dt)) := by
  have he := sp.he
  obtain ⟨hdw, hdwf, hdt⟩ := addSub_subtractExponents sp e1 e2 hw1 hw2 wf1 wf2
  generalize subtractExponents e1 e2 = diff at hdw hdwf hdt ⊢
  obtain ⟨k0, hk0⟩ : ∃ k0, sp.e = k0 + 1 := ⟨sp.e - 1, by omega⟩
  have r1 := toInt_range k0 e1 (by omega) wf1
  have r2 := toInt_range k0 e2 (by omega) wf2
  have hI : (2 : Int) ^ (k0 + 1) = 2 * 2 ^ k0 := by rw [Int.pow_succ]; omega
  have hsgn : diff.sign = decide (e1.toInt < e2.toInt) := by
    have := isNeg_iff diff hdwf
    unfold BV.sign
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    rw [this]; omega
  -- the absolute value
  obtain ⟨habs, habw⟩ := addSub_abs_v diff hdwf
  have hdtN : (e1.toInt - e2.toInt).natAbs < 2 ^ sp.e := by
    have : ((2 ^ sp.e : Nat) : Int) = (2 : Int) ^ sp.e := by push_cast; rfl
    rw [hk0] at this ⊢
    omega
  have hres : diff.abs.resize true sp.e = ⟨sp.e, (e1.toInt - e2.toInt).natAbs⟩ := by
    unfold BV.resize
    have : sp.e ≤ diff.abs.w := by rw [habw, hdw]; omega
    simp only [this, ite_true]
    simp only [BV.mk.injEq, true_and]
    rw [habs, hdt, Nat.mod_eq_of_lt hdtN]
  have hdwf' : (⟨sp.e, (e1.toInt - e2.toInt).natAbs⟩ : BV).Wf := hdtN
  obtain ⟨hl1, hl2⟩ := addSub_limit _ (sp.f + 3) hdwf'
  rw [hres]
  refine ⟨hsgn, hl2, (e1.toInt - e2.toInt).natAbs,
    if (e1.toInt - e2.toInt).natAbs < 2 ^ addressBits (sp.f + 3) then (e1.toInt - e2.toInt).natAbs
      else 2 ^ addressBits (sp.f + 3) - 1, rfl, hl1, ?_⟩
  by_cases hc : (e1.toInt - e2.toInt).natAbs < 2 ^ addressBits (sp.f + 3)
  · simp [hc]
  · have hc' := Nat.le_of_not_lt hc
    simp only [hc, ite_false]
    right
    rcases hlim with h | h
    · constructor <;> omega
    · exfalso
      have : 2 ^ sp.e ≤ 2 ^ addressBits (sp.f + 3) := Nat.pow_le_pow_right (by decide) h
      omega


/-- The smaller operand, padded, shifted right by `d` and stickied. -/
theorem addSub_sticky (nf : BV) (lim : BV) (hw : nf.w = sp.f + 1) (wf : nf.v < 2 ^ (sp.f + 1))
    (hl : lim.Wf) :
    (stickyRightShift (BV.concat nf (BV.ofNat 3 0)) lim).1.bor
      (BV.concat (BV.ofNat (sp.f + 3) 0) (BV.ofBool (stickyRightShift (BV.concat nf (BV.ofNat 3 0)) lim).2)) =
      ⟨sp.f + 4, addSubQ (nf.v * 8) lim.v⟩ ∧ nf.v * 8 < 2 ^ (sp.f + 4) ∧ addSubQ (nf.v * 8) lim.v < 2 ^ (sp.f + 4) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ sp.f := ⟨_, rfl⟩
  have e1 : 2 ^ (sp.f + 1) = 2 * a := by rw [ha, Nat.pow_succ']
  have e4 : 2 ^ (sp.f + 4) = 16 * a := by rw [ha, Nat.pow_add]; omega
  have hP2 : nf.v * 8 < 2 ^ (sp.f + 4) := by omega
  have hcw : (BV.concat nf (BV.ofNat 3 0)) = ⟨sp.f + 4, nf.v * 8⟩ := by
    unfold BV.concat BV.ofNat
    simp only [BV.mk.injEq]
    constructor
    · omega
    · simp [Nat.mod_eq_of_lt (by decide : 0 < 2 ^ 3)]
  rw [hcw]
  have hS : stickyRightShift ⟨sp.f + 4, nf.v * 8⟩ lim =
      (⟨sp.f + 4, nf.v * 8 / 2 ^ lim.v⟩, decide (nf.v * 8 % 2 ^ lim.v ≠ 0)) := by
    have hst := stickyLoop_spec lim lim.w 0 lim.v ⟨sp.f + 4, nf.v * 8⟩ false (by simp) hP2
    have hdv : lim.v < 2 ^ lim.w := hl
    simp only [Nat.mod_eq_of_lt hdv, Nat.pow_zero, Nat.mul_one, Bool.false_or] at hst
    exact Prod.ext hst.1 hst.2
  rw [hS]
  have hQ : addSubQ (nf.v * 8) lim.v < 2 ^ (sp.f + 4) := by
    unfold addSubQ
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hP2
    · cases decide (nf.v * 8 % 2 ^ lim.v ≠ 0) <;> simp <;> omega
  refine ⟨?_, hP2, hQ⟩
  unfold BV.bor BV.concat BV.ofNat BV.ofBool addSubQ
  simp

/-- The sum or difference of the two aligned magnitudes, and its sign and absolute value. -/
theorem addSub_sum (A B f1e f2e fr0 : BV) (Sint : Int) (opp : Bool) (hAw : A.w = sp.f + 4)
    (hBw : B.w = sp.f + 4) (hA : A.v < 2 ^ (sp.f + 4)) (hB : B.v < 2 ^ (sp.f + 4))
    (hf1' : f1e = A.resize false (sp.f + 4 + 2)) (hf2' : f2e = B.resize false (sp.f + 4 + 2))
    (hfr0 : fr0 = if opp then f1e.sub f2e else f1e.add f2e)
    (hS : Sint = if opp then (A.v : Int) - B.v else (A.v : Int) + B.v) :
    fr0.sign = decide (Sint < 0) ∧ fr0.abs = ⟨sp.f + 6, Sint.natAbs⟩ := by
  have hf1 : f1e = ⟨sp.f + 6, A.v⟩ := by
    rw [hf1']; unfold BV.resize
    have : ¬ sp.f + 4 + 2 ≤ A.w := by omega
    simp [this]
  have hf2 : f2e = ⟨sp.f + 6, B.v⟩ := by
    rw [hf2']; unfold BV.resize
    have : ¬ sp.f + 4 + 2 ≤ B.w := by omega
    simp [this]
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ sp.f := ⟨_, rfl⟩
  have hP5 : 2 ^ (sp.f + 5) = 32 * a := by rw [ha, Nat.pow_add]; omega
  have hP6 : 2 ^ (sp.f + 6) = 64 * a := by rw [ha, Nat.pow_add]; omega
  have hP4 : 2 ^ (sp.f + 4) = 16 * a := by rw [ha, Nat.pow_add]; omega
  have hI5 : (2 : Int) ^ (sp.f + 5) = 32 * (a : Int) := by
    have : ((2 ^ (sp.f + 5) : Nat) : Int) = (2 : Int) ^ (sp.f + 5) := by push_cast; rfl
    rw [← this, hP5]; push_cast; rfl
  have hwA : f1e.w = (sp.f + 5) + 1 := by rw [hf1]
  have hwB : f2e.w = f1e.w := by rw [hf1, hf2]
  have hwfB : f2e.Wf := by rw [hf2]; unfold BV.Wf; simp only []; omega
  have hBnn : f2e.toInt = B.v := by
    have hv2 : f2e.v = B.v := by rw [hf2]
    rw [← hv2]
    apply toInt_nonneg
    rw [hf2]; unfold BV.isNeg
    have : ¬ 2 ^ (sp.f + 6 - 1) ≤ B.v := by
      have : sp.f + 6 - 1 = sp.f + 5 := by omega
      rw [this, hP5]; omega
    show decide (0 < sp.f + 6 ∧ 2 ^ (sp.f + 6 - 1) ≤ B.v) = false
    simp only [decide_eq_false_iff_not]; intro h; exact this h.2
  have hAnn : f1e.toInt = A.v := by
    have hv1 : f1e.v = A.v := by rw [hf1]
    rw [← hv1]
    apply toInt_nonneg
    rw [hf1]; unfold BV.isNeg
    have : ¬ 2 ^ (sp.f + 6 - 1) ≤ A.v := by
      have : sp.f + 6 - 1 = sp.f + 5 := by omega
      rw [this, hP5]; omega
    show decide (0 < sp.f + 6 ∧ 2 ^ (sp.f + 6 - 1) ≤ A.v) = false
    simp only [decide_eq_false_iff_not]; intro h; exact this h.2
  have hA' : (A.v : Int) < 16 * (a : Int) := by
    have : A.v < 16 * a := by omega
    exact_mod_cast this
  have hB' : (B.v : Int) < 16 * (a : Int) := by
    have : B.v < 16 * a := by omega
    exact_mod_cast this
  have hSwf : fr0.Wf := by
    rw [hfr0]
    cases opp
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact sub_wf _ _
  have hti : fr0.toInt = Sint := by
    rw [hfr0]
    cases opp
    · exact (toInt_add (sp.f + 5) f1e f2e hwA Sint (by rw [hS, hAnn, hBnn]; simp) hwB
        (by simp [hS]; omega) (by simp [hS]; omega)).1
    · exact (toInt_sub' (sp.f + 5) f1e f2e hwA Sint (by rw [hS, hAnn, hBnn]; simp) hwB hwfB
        (by simp [hS]; omega) (by simp [hS]; omega)).1
  have hfw : fr0.w = sp.f + 6 := by
    rw [hfr0]
    cases opp <;> simp [BV.sub, BV.add, hf1]
  refine ⟨?_, ?_⟩
  · unfold BV.sign
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact (isNeg_iff fr0 hSwf).trans (by rw [hti])
  · obtain ⟨h1, h2⟩ := addSub_abs_v fr0 hSwf
    rw [hti] at h1
    calc fr0.abs = ⟨fr0.abs.w, fr0.abs.v⟩ := rfl
      _ = ⟨sp.f + 6, Sint.natAbs⟩ := by rw [h2, hfw, h1]


/-- The exponent of the result: the larger exponent plus two, in `e + 1` bits. -/
theorem addSub_exp (e ex : BV) (hw : e.w = sp.e) (wf : e.Wf)
    (hex : ex = (e.resize true (sp.e + 1)).add (BV.ofInt (sp.e + 1) 2)) :
    ex.w = sp.e + 1 ∧ ex.Wf ∧ ex.toInt = e.toInt + 2 := by
  have he := sp.he
  obtain ⟨k0, hk0⟩ : ∃ k0, sp.e = k0 + 1 := ⟨sp.e - 1, by omega⟩
  obtain ⟨a1, a2, a3⟩ := resize_toInt e (sp.e + 1) (by omega) (by omega) wf
  have r1 := toInt_range k0 e (by omega) wf
  have hI : (2 : Int) ^ (k0 + 1) = 2 * 2 ^ k0 := by rw [Int.pow_succ]; omega
  have hk2 : (2 : Int) ≤ 2 ^ k0 := by
    have : 2 ^ 1 ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  have h2 : (BV.ofInt (sp.e + 1) 2).toInt = 2 := by
    rw [hk0]; apply toInt_ofInt <;> omega
  have hwf2 : (BV.ofInt (sp.e + 1) 2).Wf := BV.wf_ofInt _ _
  have := toInt_add (k0 + 1) (e.resize true (sp.e + 1)) (BV.ofInt (sp.e + 1) 2) (by omega)
    (e.toInt + 2) (by rw [a1, h2]) (by rw [a2]; rfl) (by omega) (by omega)
  rw [hex]
  refine ⟨?_, Nat.mod_lt _ (Nat.two_pow_pos _), this.1⟩
  show (e.resize true (sp.e + 1)).w = _
  exact a2

end FloatBv
