/-
Module: `unpack` of `float_bvt` is correct

`unpack` returns the exact value of the operand in unpacked form: the flags
are those of the value, and the fraction (with the hidden bit) times the
power of two given by the signed exponent is the value, as in
`Spec/Unpacked.lean` of `../floatbv`.
-/

import FloatBv.Impl.Unpack
import FloatBv.Proof.Relation
import Floatbv.Spec.Unpacked

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

/-- What an unpacked float denotes (`ufVal` of `../floatbv` on values). -/
def ufVal (u : UFloat) : XVal :=
  if u.NaN then .nan
  else if u.infinity then .inf u.sign
  else .fin u.sign u.fraction.v (u.exponent.toInt - ((u.fraction.w : Int) - 1))

/-- A number in the range of a signed pattern is its own `toInt`. -/
theorem toInt_ofInt (k : Nat) (n : Int) (hlo : -(2 ^ k : Int) ≤ n) (hhi : n < 2 ^ k) :
    (BV.ofInt (k + 1) n).toInt = n := by
  have hP : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ']
  have hI : (((2 ^ k : Nat)) : Int) = 2 ^ k := by push_cast; rfl
  have hI1 : (((2 ^ (k + 1) : Nat)) : Int) = 2 * 2 ^ k := by rw [hP]; push_cast; rfl
  have hI2 : (2 : Int) ^ (k + 1) = 2 * 2 ^ k := by rw [Int.pow_succ]; omega
  have hpos := Nat.two_pow_pos k
  unfold BV.toInt BV.isNeg BV.ofInt
  simp only [Nat.add_sub_cancel, hI1, hI2]
  rw [← hI] at hlo hhi ⊢
  generalize 2 ^ k = H at *
  rcases Int.lt_or_le n 0 with hn | hn
  · have e1 : n % (2 * (H : Int)) = n + 2 * H := by
      rw [← Int.add_emod_right n (2 * H)]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [e1]
    have : decide (0 < k + 1 ∧ H ≤ (n + 2 * H).toNat) = true := by
      simp only [decide_eq_true_eq]; refine ⟨by omega, ?_⟩; omega
    rw [this]; simp only [ite_true]; omega
  · have e1 : n % (2 * (H : Int)) = n := Int.emod_eq_of_lt hn (by omega)
    rw [e1]
    have : decide (0 < k + 1 ∧ H ≤ n.toNat) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [this]; simp only [Bool.false_eq_true, ite_false]; omega

theorem toInt_mk (k V : Nat) :
    (BV.mk (k + 1) V).toInt = (V : Int) - if 2 ^ k ≤ V then (2 : Int) ^ (k + 1) else 0 := by
  unfold BV.toInt BV.isNeg
  simp only [Nat.add_sub_cancel]
  by_cases h : 2 ^ k ≤ V <;> simp [h]

/-- `sub_bias` of a biased exponent in `[1, 2^e - 2]` is the unbiased one. -/
theorem subBias_toInt (x : BV) (hxw : x.w = sp.e) (wf : x.Wf) (h1 : 1 ≤ x.v)
    (h2 : x.v + 2 ≤ 2 ^ sp.e) :
    (subBias sp x).toInt = (x.v : Int) - sp.bias ∧ (subBias sp x).w = sp.e := by
  obtain ⟨k, hk⟩ : ∃ k, sp.e = k + 1 := ⟨sp.e - 1, by have := sp.he; omega⟩
  obtain ⟨w, E⟩ := x
  simp only [] at hxw h1 h2 wf
  unfold BV.Wf at wf
  simp only [hk] at hxw h2 wf ⊢
  unfold subBias FSpec.bias
  simp only [hk, Nat.add_sub_cancel]
  subst hxw
  have hP : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ']
  have hpos := Nat.two_pow_pos k
  have hbias : (2 ^ k - 1) % 2 ^ (k + 1) = 2 ^ k - 1 := Nat.mod_eq_of_lt (by omega)
  have hres : (BV.resize false ⟨k + 1, E⟩ (k + 1)) = ⟨k + 1, E⟩ := by
    unfold BV.resize; simp only [Nat.le_refl, ite_true]
    rw [Nat.mod_eq_of_lt wf]
  have hv : (BV.sub ⟨k + 1, E⟩ (BV.ofNat (k + 1) (2 ^ k - 1))) =
      ⟨k + 1, (E + (2 ^ (k + 1) - (2 ^ k - 1))) % 2 ^ (k + 1)⟩ := by
    unfold BV.sub BV.ofNat
    simp only [hbias]
  rw [hres, hv]
  refine ⟨?_, rfl⟩
  rw [toInt_mk]
  have hI : (2 : Int) ^ (k + 1) = 2 * ((2 ^ k : Nat) : Int) := by
    push_cast; rw [Int.pow_succ]; omega
  rw [hI]
  simp only [hP] at wf h2 ⊢
  generalize 2 ^ k = H at wf h2 hpos ⊢
  by_cases hc : E + H + 1 < 2 * H
  · have e1 : (E + (2 * H - (H - 1))) % (2 * H) = E + H + 1 := by
      rw [show E + (2 * H - (H - 1)) = E + H + 1 by omega]; exact Nat.mod_eq_of_lt hc
    rw [e1]
    have : H ≤ E + H + 1 := by omega
    simp only [this, ite_true]
    omega
  · have e1 : (E + (2 * H - (H - 1))) % (2 * H) = E + 1 - H := by
      rw [show E + (2 * H - (H - 1)) = (E + 1 - H) + 2 * H by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e1]
    have : ¬ H ≤ E + 1 - H := by omega
    simp only [this, ite_false]
    omega

theorem unpack_flags (x : BV) (hx : x.w = sp.width) :
    (unpack sp x).NaN = (dec sp x).isNaN ∧ (unpack sp x).infinity = (dec sp x).isInf ∧
    (unpack sp x).zero = (dec sp x).isZero ∧ (unpack sp x).sign = signField x.bits := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (dec_isNaN sp x hx).symm
  · exact (dec_isInf sp x hx).symm
  · exact isZero_spec sp x hx
  · exact signBit_spec sp x hx

theorem resize_w (s : Bool) (a : BV) (w : Nat) : (a.resize s w).w = w := by
  unfold BV.resize; split <;> (try split) <;> rfl

theorem bias_k (k : Nat) (hk : sp.e = k + 1) : sp.bias + 1 = 2 ^ k := by
  unfold FSpec.bias; rw [hk, Nat.add_sub_cancel]
  have := Nat.two_pow_pos k; omega

theorem exp_denorm_toInt :
    (BV.ofInt sp.e (1 - (sp.bias : Int))).toInt = 1 - (sp.bias : Int) := by
  obtain ⟨k, hk⟩ : ∃ k, sp.e = k + 1 := ⟨sp.e - 1, by have := sp.he; omega⟩
  have hb := bias_k sp k hk
  have hk1 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by have := sp.he; omega)
    simpa using this
  have hI : (((2 ^ k : Nat)) : Int) = 2 ^ k := by push_cast; rfl
  rw [hk]
  apply toInt_ofInt
  · rw [← hI]; omega
  · rw [← hI]; omega

theorem unpack_widths (x : BV) :
    (unpack sp x).fraction.w = sp.f + 1 ∧ (unpack sp x).exponent.w = sp.e := by
  refine ⟨?_, ?_⟩
  · show 1 + sp.f = sp.f + 1; omega
  · unfold unpack
    simp only []
    split
    · rfl
    · unfold subBias BV.sub; exact resize_w _ _ _

/-- `unpack` is exact: the unpacked float denotes the value of the operand
(with `NaN`, `infinity`, `zero` the flags of the value). -/
theorem unpack_spec (x : BV) (hx : x.w = sp.width) :
    (ufVal (unpack sp x)).Same ((dec sp x).toX sp) := by
  have hw := unpack_widths sp x
  obtain ⟨hnan, hinf, -, hsgn⟩ := unpack_flags sp x hx
  have hsg : (unpack sp x).sign = x.sgn sp := by
    rw [hsgn]; unfold BV.bits; rw [hx, signField_natBits]; rfl
  have hdec := dec_eq sp x hx
  unfold ufVal
  by_cases hE : x.expo sp = sp.maxExp
  · by_cases hF : x.frac sp = 0
    · have h1 : (dec sp x) = FVal.inf (x.sgn sp) := by rw [hdec]; simp [hE, hF]
      rw [h1] at hnan hinf ⊢
      have n1 : (unpack sp x).NaN = false := by simpa [FVal.isNaN] using hnan
      have n2 : (unpack sp x).infinity = true := by simpa [FVal.isInf] using hinf
      simp only [n1, n2, hsg, Bool.false_eq_true, ite_false, ite_true, FVal.toX, XVal.Same]
    · have h1 : (dec sp x) = FVal.nan := by rw [hdec]; simp [hE, hF]
      rw [h1] at hnan ⊢
      have n1 : (unpack sp x).NaN = true := by simpa [FVal.isNaN] using hnan
      simp only [n1, ite_true, FVal.toX, XVal.Same]
  · have h1 : (dec sp x) = FVal.fin (x.sgn sp) (scaledMag sp.f (x.expo sp) (x.frac sp)) := by
      rw [hdec]; simp [hE]
    rw [h1] at hnan hinf ⊢
    have n1 : (unpack sp x).NaN = false := by simpa [FVal.isNaN] using hnan
    have n2 : (unpack sp x).infinity = false := by simpa [FVal.isInf] using hinf
    simp only [n1, n2, hsg, Bool.false_eq_true, ite_false, FVal.toX, XVal.Same, true_and]
    have hfrac : (unpack sp x).fraction =
        ⟨1 + sp.f, (isnormal sp x).toNat * 2 ^ sp.f + x.frac sp⟩ := by
      unfold unpack; simp only []; unfold BV.concat; rw [getFraction_eq]; rfl
    have hnorm := isnormal_eq sp x
    have hq : sp.qmin = 1 - (sp.bias : Int) - sp.f := rfl
    simp only [hfrac, hq]
    have hEw : x.expo sp < 2 ^ sp.e := Nat.mod_lt _ (Nat.two_pow_pos _)
    by_cases hE0 : x.expo sp = 0
    · have hn : isnormal sp x = false := by rw [hnorm]; simp [hE0]
      have hex : (unpack sp x).exponent = BV.ofInt sp.e (1 - (sp.bias : Int)) := by
        unfold unpack; simp only [exponentAllZeros_eq, hE0]; simp
      rw [hex, exp_denorm_toInt, hn]
      have e1 : scaledMag sp.f (x.expo sp) (x.frac sp) = x.frac sp := by
        unfold scaledMag; simp [hE0]
      rw [e1]
      have e2 : ((1 - (sp.bias : Int)) - (((1 + sp.f : Nat) : Int) - 1) -
          min ((1 - (sp.bias : Int)) - (((1 + sp.f : Nat) : Int) - 1))
            (1 - (sp.bias : Int) - sp.f)) = 0 := by omega
      simp only [e2]
      have e3 : ((1 - (sp.bias : Int)) - sp.f -
          min ((1 - (sp.bias : Int)) - (((1 + sp.f : Nat) : Int) - 1))
            (1 - (sp.bias : Int) - sp.f)) = 0 := by omega
      simp only [e3]
      simp
    · have hn : isnormal sp x = true := by rw [hnorm]; simp [hE0, hE]
      have hex : (unpack sp x).exponent = subBias sp ⟨sp.e, x.expo sp⟩ := by
        unfold unpack
        simp only [exponentAllZeros_eq, hE0]
        simp [getExponent_eq]
      have hmax : x.expo sp + 2 ≤ 2 ^ sp.e := by
        have : sp.maxExp = 2 ^ sp.e - 1 := rfl
        omega
      obtain ⟨hs1, -⟩ := subBias_toInt sp ⟨sp.e, x.expo sp⟩ rfl hEw (Nat.one_le_iff_ne_zero.mpr hE0) hmax
      rw [hex, hs1, hn]
      have e1 : scaledMag sp.f (x.expo sp) (x.frac sp) =
          (2 ^ sp.f + x.frac sp) * 2 ^ (x.expo sp - 1) := by
        unfold scaledMag; simp [hE0]
      rw [e1]
      have e2 : (((x.expo sp : Nat) : Int) - (sp.bias : Int) - (((1 + sp.f : Nat) : Int) - 1) -
          min (((x.expo sp : Nat) : Int) - (sp.bias : Int) - (((1 + sp.f : Nat) : Int) - 1))
            (1 - (sp.bias : Int) - sp.f)).toNat = x.expo sp - 1 := by omega
      have e3 : ((1 - (sp.bias : Int) - sp.f) -
          min (((x.expo sp : Nat) : Int) - (sp.bias : Int) - (((1 + sp.f : Nat) : Int) - 1))
            (1 - (sp.bias : Int) - sp.f)).toNat = 0 := by omega
      rw [e2, e3]
      simp only [Bool.toNat_true, Nat.one_mul]
      push_cast
      simp

/-- A finite value unpacks to a fraction `F'` and exponent `ex` with
`N = F' * 2^k` and `ex = qmin + f + k`; the fraction has the hidden bit,
and is at least `2^f` when the exponent is positive. -/
theorem unpack_fin (x : BV) (hx : x.w = sp.width) (s : Bool) (N : Nat)
    (hdec : dec sp x = FVal.fin s N) :
    ∃ k : Nat, (unpack sp x).sign = s ∧ (unpack sp x).fraction.w = sp.f + 1 ∧
      (unpack sp x).fraction.v < 2 ^ (sp.f + 1) ∧
      N = (unpack sp x).fraction.v * 2 ^ k ∧
      (unpack sp x).exponent.toInt = sp.qmin + sp.f + k ∧
      (1 ≤ (unpack sp x).exponent.toInt → 2 ^ sp.f ≤ (unpack sp x).fraction.v) := by
  have hw := unpack_widths sp x
  obtain ⟨hnan, hinf, -, hsgn⟩ := unpack_flags sp x hx
  have hsg : (unpack sp x).sign = x.sgn sp := by
    rw [hsgn]; unfold BV.bits; rw [hx, signField_natBits]; rfl
  have hd := dec_eq sp x hx
  rw [hdec] at hd
  have hE : ¬ x.expo sp = sp.maxExp := by
    intro h; simp only [h, ite_true] at hd; split at hd <;> cases hd
  simp only [hE, ite_false] at hd
  obtain ⟨hs, hN⟩ := FVal.fin.inj hd.symm
  have hfrac : (unpack sp x).fraction =
      ⟨1 + sp.f, (isnormal sp x).toNat * 2 ^ sp.f + x.frac sp⟩ := by
    unfold unpack; simp only []; unfold BV.concat; rw [getFraction_eq]; rfl
  have hnorm := isnormal_eq sp x
  have hq : sp.qmin = 1 - (sp.bias : Int) - sp.f := rfl
  have hEw : x.expo sp < 2 ^ sp.e := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hFw : x.frac sp < 2 ^ sp.f := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hb1 : 1 ≤ sp.bias := by
    have := sp.he
    have : 2 ^ 1 ≤ 2 ^ (sp.e - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold FSpec.bias; omega
  have hf : (unpack sp x).fraction.v = (isnormal sp x).toNat * 2 ^ sp.f + x.frac sp := by
    rw [hfrac]
  by_cases hE0 : x.expo sp = 0
  · have hn : isnormal sp x = false := by rw [hnorm]; simp [hE0]
    have hex : (unpack sp x).exponent = BV.ofInt sp.e (1 - (sp.bias : Int)) := by
      unfold unpack; simp only [exponentAllZeros_eq, hE0]; simp
    have e1 : scaledMag sp.f (x.expo sp) (x.frac sp) = x.frac sp := by
      unfold scaledMag; simp [hE0]
    rw [hf, hn] at *
    refine ⟨0, hsg.trans hs, hw.1, ?_, ?_, ?_, ?_⟩
    · simp only [Bool.toNat_false, Nat.zero_mul, Nat.zero_add]
      have : 2 ^ sp.f < 2 ^ (sp.f + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    · rw [← hN, e1]; simp
    · rw [hex, exp_denorm_toInt, hq]; omega
    · intro h; rw [hex, exp_denorm_toInt] at h; omega
  · have hn : isnormal sp x = true := by rw [hnorm]; simp [hE0, hE]
    have hex : (unpack sp x).exponent = subBias sp ⟨sp.e, x.expo sp⟩ := by
      unfold unpack
      simp only [exponentAllZeros_eq, hE0]
      simp [getExponent_eq]
    have hmax : x.expo sp + 2 ≤ 2 ^ sp.e := by
      have : sp.maxExp = 2 ^ sp.e - 1 := rfl
      omega
    obtain ⟨hs1, -⟩ := subBias_toInt sp ⟨sp.e, x.expo sp⟩ rfl hEw
      (Nat.one_le_iff_ne_zero.mpr hE0) hmax
    have e1 : scaledMag sp.f (x.expo sp) (x.frac sp) =
        (2 ^ sp.f + x.frac sp) * 2 ^ (x.expo sp - 1) := by
      unfold scaledMag; simp [hE0]
    rw [hf, hn] at *
    simp only [Bool.toNat_true, Nat.one_mul] at *
    refine ⟨x.expo sp - 1, hsg.trans hs, hw.1, ?_, ?_, ?_, ?_⟩
    · have : 2 ^ (sp.f + 1) = 2 * 2 ^ sp.f := by rw [Nat.pow_succ']
      omega
    · rw [← hN, e1]
    · rw [hex, hs1, hq]
      have : 1 ≤ x.expo sp := Nat.one_le_iff_ne_zero.mpr hE0
      omega
    · intro _; omega

end FloatBv
