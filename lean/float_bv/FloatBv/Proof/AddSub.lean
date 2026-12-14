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


/-- The stages of `add_sub` from the operands of the sum to the sign and absolute value of the
sum of the aligned magnitudes. -/
theorem addSub_stage (uA uB : UFloat) (hA : AddSubOk sp uA) (hB : AddSubOk sp uB) (opp : Bool)
    (lim : BV) (d : Nat) (hv : lim.v = d) (hw : lim.Wf) (Sint : Int)
    (hS : Sint = if opp then ((uA.fraction.v * 8 : Nat) : Int) - (addSubQ (uB.fraction.v * 8) d : Nat)
      else ((uA.fraction.v * 8 : Nat) : Int) + (addSubQ (uB.fraction.v * 8) d : Nat))
    (f1e f2e fr0 : BV)
    (hf1 : f1e = (BV.concat uA.fraction (BV.ofNat 3 0)).resize false (sp.f + 4 + 2))
    (hf2 : f2e = ((stickyRightShift (BV.concat uB.fraction (BV.ofNat 3 0)) lim).1.bor
      (BV.concat (BV.ofNat (sp.f + 3) 0)
        (BV.ofBool (stickyRightShift (BV.concat uB.fraction (BV.ofNat 3 0)) lim).2))).resize false
      (sp.f + 4 + 2))
    (hfr0 : fr0 = if opp then f1e.sub f2e else f1e.add f2e) :
    fr0.sign = decide (Sint < 0) ∧ fr0.abs = ⟨sp.f + 6, Sint.natAbs⟩ := by
  obtain ⟨hs1, hs2, hs3⟩ := addSub_sticky sp uB.fraction lim hB.fw hB.fwf hw
  have hcw : (BV.concat uA.fraction (BV.ofNat 3 0)) = ⟨sp.f + 4, uA.fraction.v * 8⟩ := by
    unfold BV.concat BV.ofNat
    simp only [BV.mk.injEq]
    constructor
    · rw [hA.fw]
    · simp [Nat.mod_eq_of_lt (by decide : 0 < 2 ^ 3)]
  have hP2 : uA.fraction.v * 8 < 2 ^ (sp.f + 4) := by
    obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ sp.f := ⟨_, rfl⟩
    have e1 : 2 ^ (sp.f + 1) = 2 * a := by rw [ha, Nat.pow_succ']
    have e4 : 2 ^ (sp.f + 4) = 16 * a := by rw [ha, Nat.pow_add]; omega
    have := hA.fwf
    omega
  rw [hs1] at hf2
  rw [hcw] at hf1
  refine addSub_sum sp ⟨sp.f + 4, uA.fraction.v * 8⟩ ⟨sp.f + 4, addSubQ (uB.fraction.v * 8) lim.v⟩
    f1e f2e fr0 Sint opp rfl rfl hP2 hs3 hf1 hf2 hfr0 ?_
  rw [hS, hv]


/-- The record `add_sub` hands to the rounder, as the arithmetic of its stages. -/
theorem addSubUFloat_fields (u1 u2 : UFloat) (b : RMBits) (h1 : AddSubOk sp u1)
    (h2 : AddSubOk sp u2)
    (hlim : sp.f + 3 < 2 ^ addressBits (sp.f + 3) ∨ sp.e ≤ addressBits (sp.f + 3)) :
    ∃ (sw : Bool) (uA uB : UFloat) (Sint : Int) (dt d : Nat),
      sw = decide (u1.exponent.toInt < u2.exponent.toInt) ∧
      uA = (if sw then u2 else u1) ∧ uB = (if sw then u1 else u2) ∧
      (dt : Int) = uA.exponent.toInt - uB.exponent.toInt ∧ uB.exponent.toInt ≤ uA.exponent.toInt ∧
      (d = dt ∨ (sp.f + 3 ≤ d ∧ d ≤ dt)) ∧
      Sint = (if u1.sign != u2.sign then ((uA.fraction.v * 8 : Nat) : Int) - (addSubQ (uB.fraction.v * 8) d : Nat)
        else ((uA.fraction.v * 8 : Nat) : Int) + (addSubQ (uB.fraction.v * 8) d : Nat)) ∧
      (addSubUFloat sp u1 u2 b).fraction = ⟨sp.f + 6, Sint.natAbs⟩ ∧
      (addSubUFloat sp u1 u2 b).exponent.w = sp.e + 1 ∧
      (addSubUFloat sp u1 u2 b).exponent.Wf ∧
      (addSubUFloat sp u1 u2 b).exponent.toInt = uA.exponent.toInt + 2 ∧
      (addSubUFloat sp u1 u2 b).NaN =
        ((u1.infinity && u2.infinity && (u1.sign != u2.sign)) || (u1.NaN || u2.NaN)) ∧
      (addSubUFloat sp u1 u2 b).infinity =
        (!(addSubUFloat sp u1 u2 b).NaN && (u1.infinity || u2.infinity)) ∧
      (addSubUFloat sp u1 u2 b).zero =
        (!((addSubUFloat sp u1 u2 b).infinity || (addSubUFloat sp u1 u2 b).NaN) &&
          decide (Sint.natAbs = 0)) ∧
      (addSubUFloat sp u1 u2 b).sign =
        (if (addSubUFloat sp u1 u2 b).infinity then (if u1.infinity then u1.sign else u2.sign)
         else if (addSubUFloat sp u1 u2 b).zero then
           (if b.minusInf then u1.sign || u2.sign else u1.sign && u2.sign)
         else (uA.sign != decide (Sint < 0))) := by
  have he := sp.he
  obtain ⟨hdist1, hdist2, dt, d, hdt, hlv, hd⟩ :=
    addSub_distance sp u1.exponent u2.exponent h1.ew h2.ew h1.ewf h2.ewf hlim
  by_cases hs : (subtractExponents u1.exponent u2.exponent).sign = true
  · have hE : u1.exponent.toInt < u2.exponent.toInt := by
      rw [hs] at hdist1; simpa using hdist1
    obtain ⟨Sint, hS⟩ : ∃ Sint : Int, Sint = (if u1.sign != u2.sign then
        ((u2.fraction.v * 8 : Nat) : Int) - (addSubQ (u1.fraction.v * 8) d : Nat)
        else ((u2.fraction.v * 8 : Nat) : Int) + (addSubQ (u1.fraction.v * 8) d : Nat)) := ⟨_, rfl⟩
    obtain ⟨hst, hsabs⟩ := addSub_stage sp u2 u1 h2 h1 (u1.sign != u2.sign)
      (limitDistance ((subtractExponents u1.exponent u2.exponent).abs.resize true sp.e) (sp.f + 3))
      d hlv hdist2 Sint hS _ _ _ rfl rfl rfl
    obtain ⟨hexw, hexwf, hext⟩ := addSub_exp sp u2.exponent _ h2.ew h2.ewf rfl
    refine ⟨true, u2, u1, Sint, dt, d, by simpa using hE, rfl, rfl, by omega, by omega, hd,
      hS, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
    · unfold addSubUFloat; dsimp only; simp only [hs, ite_true]; exact hsabs
    · unfold addSubUFloat; dsimp only; simp only [hs, ite_true]; exact hexw
    · unfold addSubUFloat; dsimp only; simp only [hs, ite_true]; exact hexwf
    · unfold addSubUFloat; dsimp only; simp only [hs, ite_true]; exact hext
    · unfold addSubUFloat; dsimp only; simp only [hs, ite_true]
      rw [hsabs]
      simp [BV.ofNat]
    · unfold addSubUFloat; dsimp only; simp only [hs, hst, ite_true]
  · have hs : (subtractExponents u1.exponent u2.exponent).sign = false := by simpa using hs
    have hE : ¬ u1.exponent.toInt < u2.exponent.toInt := by
      rw [hs] at hdist1; simpa using hdist1.symm
    obtain ⟨Sint, hS⟩ : ∃ Sint : Int, Sint = (if u1.sign != u2.sign then
        ((u1.fraction.v * 8 : Nat) : Int) - (addSubQ (u2.fraction.v * 8) d : Nat)
        else ((u1.fraction.v * 8 : Nat) : Int) + (addSubQ (u2.fraction.v * 8) d : Nat)) := ⟨_, rfl⟩
    obtain ⟨hst, hsabs⟩ := addSub_stage sp u1 u2 h1 h2 (u1.sign != u2.sign)
      (limitDistance ((subtractExponents u1.exponent u2.exponent).abs.resize true sp.e) (sp.f + 3))
      d hlv hdist2 Sint hS _ _ _ rfl rfl rfl
    obtain ⟨hexw, hexwf, hext⟩ := addSub_exp sp u1.exponent _ h1.ew h1.ewf rfl
    refine ⟨false, u1, u2, Sint, dt, d, by simpa using hE, rfl, rfl, by omega, by omega, hd,
      hS, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
    · unfold addSubUFloat; dsimp only; simp only [hs, Bool.false_eq_true, ite_false]; exact hsabs
    · unfold addSubUFloat; dsimp only; simp only [hs, Bool.false_eq_true, ite_false]; exact hexw
    · unfold addSubUFloat; dsimp only; simp only [hs, Bool.false_eq_true, ite_false]; exact hexwf
    · unfold addSubUFloat; dsimp only; simp only [hs, Bool.false_eq_true, ite_false]; exact hext
    · unfold addSubUFloat; dsimp only; simp only [hs, Bool.false_eq_true, ite_false]
      rw [hsabs]
      simp [BV.ofNat]
    · unfold addSubUFloat; dsimp only; simp only [hs, hst, Bool.false_eq_true, ite_false]

end FloatBv
