/-
Module: classification, `abs`, negation and `sign_bit` of `float_bvt`

For a `floatbv` operand `a` of width `spec.width()`, each predicate of
`Impl/Classify.lean` is the corresponding property of the value `dec sp a`
(`Proof/Bridge.lean`), and `abs` and negation act on that value as IEEE's
do.
-/

import FloatBv.Impl.Classify
import FloatBv.Proof.Bridge

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

theorem width_eq : sp.width = sp.f + sp.e + 1 := rfl

theorem magMask_v (k : Nat) : (magMask (k + 1)).v = 2 ^ k - 1 := by
  unfold magMask BV.ofNat
  show (2 ^ k - 1) % 2 ^ (k + 1) = 2 ^ k - 1
  have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ' ▸ rfl
  have := Nat.two_pow_pos k
  exact Nat.mod_eq_of_lt (by omega)

theorem getExponent_eq (a : BV) : getExponent sp a = ⟨sp.e, a.expo sp⟩ := rfl

theorem getFraction_eq (a : BV) : getFraction sp a = ⟨sp.f, a.frac sp⟩ := by
  unfold getFraction BV.extractbits BV.frac
  simp

theorem exponentAllOnes_eq (a : BV) : exponentAllOnes sp a = decide (a.expo sp = sp.maxExp) := by
  unfold exponentAllOnes FSpec.maxExp
  rw [getExponent_eq]
  exact Bool.eq_iff_iff.mpr (by simp [BV.mk.injEq])

theorem exponentAllZeros_eq (a : BV) : exponentAllZeros sp a = decide (a.expo sp = 0) := by
  unfold exponentAllZeros
  rw [getExponent_eq]
  exact Bool.eq_iff_iff.mpr (by simp [BV.mk.injEq])

theorem fractionAllZeros_eq (a : BV) : fractionAllZeros sp a = decide (a.frac sp = 0) := by
  unfold fractionAllZeros
  rw [getFraction_eq]
  exact Bool.eq_iff_iff.mpr (by simp [BV.mk.injEq])

theorem isnan_eq (a : BV) :
    isnan sp a = (decide (a.expo sp = sp.maxExp) && !decide (a.frac sp = 0)) := by
  unfold isnan; rw [exponentAllOnes_eq, fractionAllZeros_eq]

theorem isinf_eq (a : BV) :
    isinf sp a = (decide (a.expo sp = sp.maxExp) && decide (a.frac sp = 0)) := by
  unfold isinf; rw [exponentAllOnes_eq, fractionAllZeros_eq]

theorem isnormal_eq (a : BV) :
    isnormal sp a = decide (a.expo sp ≠ 0 ∧ a.expo sp ≠ sp.maxExp) := by
  unfold isnormal; rw [exponentAllZeros_eq, exponentAllOnes_eq]
  by_cases h1 : a.expo sp = 0 <;> by_cases h2 : a.expo sp = sp.maxExp <;> simp [h1, h2]

theorem dec_isNaN (a : BV) (h : a.w = sp.width) : (dec sp a).isNaN = isnan sp a := by
  rw [isnan_eq]; unfold dec BV.bits; rw [decode_isNaN, h, expField_natBits, fracField_natBits]
  rfl

theorem dec_isInf (a : BV) (h : a.w = sp.width) : (dec sp a).isInf = isinf sp a := by
  rw [isinf_eq]; unfold dec BV.bits; rw [decode_isInf, h, expField_natBits, fracField_natBits]
  rfl

/-- `isnan` is IEEE's NaN test. -/
theorem isnan_spec (a : BV) (h : a.w = sp.width) : isnan sp a = (dec sp a).isNaN :=
  (dec_isNaN sp a h).symm

/-- `isinf` is IEEE's infinity test. -/
theorem isinf_spec (a : BV) (h : a.w = sp.width) : isinf sp a = (dec sp a).isInf :=
  (dec_isInf sp a h).symm

/-- `isfinite` is IEEE's finiteness test. -/
theorem isfinite_spec (a : BV) (h : a.w = sp.width) :
    isfinite sp a = !((dec sp a).isInf || (dec sp a).isNaN) := by
  unfold isfinite; rw [dec_isInf sp a h, dec_isNaN sp a h]

/-! ### Zero -/

/-- The low `f + e` bits as `fraction + 2^f * exponent`. -/
theorem split_fields (a : BV) : a.v % 2 ^ (sp.f + sp.e) = a.frac sp + 2 ^ sp.f * a.expo sp := by
  unfold BV.frac BV.expo
  have h1 : a.v % 2 ^ (sp.f + sp.e) % 2 ^ sp.f = a.v % 2 ^ sp.f := by
    rw [Nat.pow_add, Nat.mod_mul_right_mod]
  have h2 : a.v % 2 ^ (sp.f + sp.e) / 2 ^ sp.f = a.v / 2 ^ sp.f % 2 ^ sp.e := by
    rw [Nat.pow_add, Nat.mod_mul_right_div_self]
  have := Nat.mod_add_div (a.v % 2 ^ (sp.f + sp.e)) (2 ^ sp.f)
  rw [h1, h2] at this
  omega

theorem band_mask (a : BV) (h : a.w = sp.width) :
    a.band (magMask a.w) = ⟨a.w, a.v % 2 ^ (sp.f + sp.e)⟩ := by
  have e : a.w = (sp.f + sp.e) + 1 := h
  unfold BV.band
  rw [e, magMask_v, Nat.and_two_pow_sub_one_eq_mod]

theorem isZero_fin (s : Bool) (N : Nat) : (FVal.fin s N).isZero = decide (N = 0) := by
  cases N <;> simp [FVal.isZero]

theorem isZero_spec (a : BV) (h : a.w = sp.width) : isZero a = (dec sp a).isZero := by
  unfold isZero
  rw [band_mask sp a h, dec_eq sp a h]
  have hs := split_fields sp a
  have hm := maxExp_pos sp
  have hkz := key_zero sp.f (a.expo sp) (a.frac sp)
  by_cases hE : a.expo sp = sp.maxExp
  · have hne : a.v % 2 ^ (sp.f + sp.e) ≠ 0 := by
      intro h0; rw [h0] at hs; have := hkz.mp hs.symm; omega
    have : (⟨a.w, a.v % 2 ^ (sp.f + sp.e)⟩ : BV) ≠ ⟨a.w, 0⟩ := by
      intro h'; exact hne (BV.mk.inj h').2
    simp only [hE, ite_true]
    split <;> simp [this, FVal.isZero]
  · simp only [hE, ite_false, isZero_fin]
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq, scaledMag_eq_zero, BV.mk.injEq, true_and]
      rw [hs]; exact hkz)

/-! ### Sign, `abs` and negation -/

theorem beq_one_eq_decide (n : Nat) : (n == 1) = decide (n = 1) :=
  Bool.eq_iff_iff.mpr (by simp)

theorem signBit_eq (a : BV) (h : a.w = sp.width) : signBit a = a.sgn sp := by
  unfold signBit BV.extractbit BV.sgn
  rw [h, beq_one_eq_decide]
  rfl

theorem signBit_spec (a : BV) (h : a.w = sp.width) : signBit a = signField a.bits := by
  rw [signBit_eq sp a h]; unfold BV.bits; rw [h, signField_natBits]; rfl

theorem abs_w (a : BV) : (abs a).w = a.w := rfl

theorem fields_abs (a : BV) (h : a.w = sp.width) :
    (abs a).frac sp = a.frac sp ∧ (abs a).expo sp = a.expo sp ∧ (abs a).sgn sp = false := by
  have e : a.w = (sp.f + sp.e) + 1 := h
  have hv : (abs a).v = a.v % 2 ^ (sp.f + sp.e) := by
    have := band_mask sp a h
    unfold abs; rw [this]
  refine ⟨?_, ?_, ?_⟩
  · unfold BV.frac; rw [hv, Nat.pow_add, Nat.mod_mul_right_mod]
  · unfold BV.expo; rw [hv, Nat.pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod]
  · unfold BV.sgn; rw [hv]
    have : a.v % 2 ^ (sp.f + sp.e) / 2 ^ (sp.f + sp.e) = 0 :=
      Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
    simp [this]

/-- `abs` clears the sign of the value, NaN included. -/
theorem abs_spec (a : BV) (h : a.w = sp.width) : dec sp (abs a) = (dec sp a).abs := by
  obtain ⟨h1, h2, h3⟩ := fields_abs sp a h
  have hw : (abs a).w = sp.width := h
  rw [dec_eq sp (abs a) hw, dec_eq sp a h, h1, h2, h3]
  split
  · split <;> rfl
  · rfl

theorem fields_negation (a : BV) (h : a.w = sp.width) :
    (negation a).frac sp = a.frac sp ∧ (negation a).expo sp = a.expo sp ∧
      (negation a).sgn sp = !(a.sgn sp) := by
  have e : a.w = (sp.f + sp.e) + 1 := h
  have hv : (negation a).v = a.v ^^^ 2 ^ (sp.f + sp.e) := by
    unfold negation BV.bxor BV.ofNat
    show a.v ^^^ (2 ^ (a.w - 1) % 2 ^ a.w) = _
    have h1 : 2 ^ (a.w - 1) % 2 ^ a.w = 2 ^ (sp.f + sp.e) := by
      rw [e, Nat.add_sub_cancel]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [h1]
  refine ⟨?_, ?_, ?_⟩
  · unfold BV.frac; rw [hv, Nat.xor_mod_two_pow]
    have : 2 ^ (sp.f + sp.e) % 2 ^ sp.f = 0 := by
      rw [Nat.pow_add]; exact Nat.mul_mod_right _ _
    rw [this]; simp
  · unfold BV.expo; rw [hv, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]
    have h1 : 2 ^ (sp.f + sp.e) / 2 ^ sp.f = 2 ^ sp.e := by
      rw [Nat.pow_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    rw [h1, Nat.mod_self]; simp
  · unfold BV.sgn; rw [hv, Nat.xor_div_two_pow, Nat.div_self (Nat.two_pow_pos _),
      show (2 : Nat) = 2 ^ 1 from rfl, Nat.xor_mod_two_pow]
    generalize a.v / 2 ^ (sp.f + sp.e) = x
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, show (2 : Nat) ^ 1 = 2 from rfl]

/-- Negation flips the sign of the value (and keeps NaN). -/
theorem negation_spec (a : BV) (h : a.w = sp.width) : dec sp (negation a) = (dec sp a).neg := by
  obtain ⟨h1, h2, h3⟩ := fields_negation sp a h
  have hw : (negation a).w = sp.width := h
  rw [dec_eq sp (negation a) hw, dec_eq sp a h, h1, h2, h3]
  split
  · split <;> rfl
  · rfl

/-! ### The rounding-mode bits -/

theorem ofNat_small (w k : Nat) (hw : 3 ≤ w) (hk : k < 8) : BV.ofNat w k = ⟨w, k⟩ := by
  unfold BV.ofNat
  have : 2 ^ 3 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  simp only [BV.mk.injEq, true_and]
  exact Nat.mod_eq_of_lt (by omega)

/-- `rounding_mode_bitst::get` on the value `rmCode r` of a rounding-mode
operand at least three bits wide is one-hot for `r`. -/
theorem rmBits_get (r : RM) (w : Nat) (hw : 3 ≤ w) :
    let b := RMBits.get ⟨w, rmCode r⟩
    b.even = decide (r = .even) ∧ b.zero = decide (r = .zero) ∧
    b.plusInf = decide (r = .plusInf) ∧ b.minusInf = decide (r = .minusInf) ∧
    b.away = decide (r = .away) := by
  intro b
  unfold b RMBits.get
  simp only [ofNat_small w 0 hw (by decide), ofNat_small w 1 hw (by decide),
    ofNat_small w 2 hw (by decide), ofNat_small w 3 hw (by decide),
    ofNat_small w 4 hw (by decide)]
  cases r <;> simp [rmCode]

end FloatBv
