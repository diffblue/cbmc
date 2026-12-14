/-
Module: facts about `unpack` that `add_sub` needs

A finite operand unpacks to a fraction that has the hidden bit exactly when
its exponent is above the minimal one (`addSub_unpack_fin`, a variant of
`unpack_fin` with that conclusion), and every operand unpacks to a fraction
of `f + 1` bits and an exponent of `e` bits.
-/

import FloatBv.Proof.AddSubCircuit

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

theorem addSub_unpack_fin (x : BV) (hx : x.w = sp.width) (s : Bool) (N : Nat)
    (hdec : dec sp x = FVal.fin s N) :
    ∃ k : Nat, (unpack sp x).sign = s ∧ (unpack sp x).fraction.w = sp.f + 1 ∧
      (unpack sp x).fraction.v < 2 ^ (sp.f + 1) ∧
      N = (unpack sp x).fraction.v * 2 ^ k ∧
      (unpack sp x).exponent.toInt = sp.qmin + sp.f + k ∧
      (0 < k → 2 ^ sp.f ≤ (unpack sp x).fraction.v) := by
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
    · intro h; omega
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
    · intro _
      have : 2 ^ sp.f ≤ 2 ^ sp.f + x.frac sp := Nat.le_add_right _ _
      omega



/-- What `add_sub` needs of an unpacked operand: its shape, and for a finite one that the
fraction has the hidden bit above the minimal exponent. -/
structure AddSubOk (u : UFloat) : Prop where
  fw : u.fraction.w = sp.f + 1
  fwf : u.fraction.v < 2 ^ (sp.f + 1)
  ew : u.exponent.w = sp.e
  ewf : u.exponent.Wf
  fin : u.NaN = false → u.infinity = false →
    1 - (sp.bias : Int) ≤ u.exponent.toInt ∧
    (1 - (sp.bias : Int) < u.exponent.toInt → 2 ^ sp.f ≤ u.fraction.v)

theorem addSub_unpack_ok (x : BV) (hx : x.w = sp.width) : AddSubOk sp (unpack sp x) := by
  have hw := unpack_widths sp x
  obtain ⟨hnan, hinf, -, -⟩ := unpack_flags sp x hx
  refine ⟨hw.1, ?_, hw.2, unpack_exponent_wf sp x, ?_⟩
  · have hfrac : (unpack sp x).fraction =
        ⟨1 + sp.f, (isnormal sp x).toNat * 2 ^ sp.f + x.frac sp⟩ := by
      unfold unpack; simp only []; unfold BV.concat; rw [getFraction_eq]; rfl
    rw [hfrac]
    show (isnormal sp x).toNat * 2 ^ sp.f + x.frac sp < 2 ^ (sp.f + 1)
    have hF : x.frac sp < 2 ^ sp.f := Nat.mod_lt _ (Nat.two_pow_pos _)
    have : 2 ^ (sp.f + 1) = 2 * 2 ^ sp.f := by rw [Nat.pow_succ']
    cases isnormal sp x <;> simp <;> omega
  · intro h1 h2
    rw [hnan] at h1
    rw [hinf] at h2
    cases hd : dec sp x with
    | nan => rw [hd] at h1; simp [FVal.isNaN] at h1
    | inf s => rw [hd] at h2; simp [FVal.isInf] at h2
    | fin s N =>
      obtain ⟨k, -, -, -, -, h5, h6⟩ := addSub_unpack_fin sp x hx s N hd
      have hq : sp.qmin = 1 - (sp.bias : Int) - sp.f := rfl
      refine ⟨by omega, fun h => h6 (by omega)⟩

end FloatBv
