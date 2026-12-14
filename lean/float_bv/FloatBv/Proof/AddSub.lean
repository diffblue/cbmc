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


/-! ### NaN and infinity pass through the rounder whatever the rest of the record holds -/

theorem addSub_roundFraction_flags (b : RMBits) (u : UFloat) :
    (roundFraction sp b u).NaN = u.NaN ∧ (roundFraction sp b u).infinity = u.infinity ∧
    (roundFraction sp b u).sign = u.sign := by
  unfold roundFraction
  by_cases h1 : u.fraction.w < sp.f + 1
  · rw [ite_pos' h1]; exact ⟨rfl, rfl, rfl⟩
  · rw [ite_neg' h1]
    by_cases h2 : u.fraction.w = sp.f + 1
    · rw [ite_pos' h2]; exact ⟨rfl, rfl, rfl⟩
    · rw [ite_neg' h2]; exact ⟨rfl, rfl, rfl⟩

theorem addSub_roundExponent_flags (b : RMBits) (u : UFloat) :
    (roundExponent sp b u).NaN = u.NaN ∧ (roundExponent sp b u).sign = u.sign ∧
    (u.infinity = true → (roundExponent sp b u).infinity = true) := by
  unfold roundExponent
  by_cases h : u.exponent.w = sp.e
  · rw [ite_pos' h]; exact ⟨rfl, rfl, fun h => h⟩
  · rw [ite_neg' h]
    exact ⟨rfl, rfl, fun h => by simp [h]⟩

/-- A NaN or an infinity comes out of `rounder` as such, whatever the fraction and the exponent. -/
theorem addSub_rounder_nonfinite (b : RMBits) (u : UFloat) :
    (rounder sp b u).w = sp.width ∧ (u.NaN = true → dec sp (rounder sp b u) = FVal.nan) ∧
    (u.NaN = false → u.infinity = true → dec sp (rounder sp b u) = FVal.inf u.sign) := by
  have hrd := rounder_def sp b u
  generalize hX : roundExponent sp b (roundFraction sp b
      { sign := u.sign, infinity := u.infinity, zero := false, NaN := u.NaN,
        fraction := (denormalizationShift sp (normalizationShift u.fraction (rounderEx0 sp u)).1
          (normalizationShift u.fraction (rounderEx0 sp u)).2).1,
        exponent := (denormalizationShift sp (normalizationShift u.fraction (rounderEx0 sp u)).1
          (normalizationShift u.fraction (rounderEx0 sp u)).2).2 }) = X at hrd
  obtain ⟨hf1, hf2, hf3⟩ := addSub_roundFraction_flags sp b
      { sign := u.sign, infinity := u.infinity, zero := false, NaN := u.NaN,
        fraction := (denormalizationShift sp (normalizationShift u.fraction (rounderEx0 sp u)).1
          (normalizationShift u.fraction (rounderEx0 sp u)).2).1,
        exponent := (denormalizationShift sp (normalizationShift u.fraction (rounderEx0 sp u)).1
          (normalizationShift u.fraction (rounderEx0 sp u)).2).2 }
  obtain ⟨he1, he2, he3⟩ := addSub_roundExponent_flags sp b (roundFraction sp b
      { sign := u.sign, infinity := u.infinity, zero := false, NaN := u.NaN,
        fraction := (denormalizationShift sp (normalizationShift u.fraction (rounderEx0 sp u)).1
          (normalizationShift u.fraction (rounderEx0 sp u)).2).1,
        exponent := (denormalizationShift sp (normalizationShift u.fraction (rounderEx0 sp u)).1
          (normalizationShift u.fraction (rounderEx0 sp u)).2).2 })
  rw [hX] at he1 he2 he3
  simp only [] at hf1 hf2 hf3
  rw [hf1] at he1
  rw [hf3] at he2
  rw [hf2] at he3
  have hbn : (bias sp X).NaN = X.NaN := rfl
  have hbi : (bias sp X).infinity = X.infinity := rfl
  have hbs : (bias sp X).sign = X.sign := rfl
  have hfw : (bias sp X).fraction.w = sp.f := by
    unfold bias; simp only []; rfl
  have hew : (bias sp X).exponent.w = sp.e := by
    unfold bias; simp only []
    split
    · rfl
    · unfold addBias BV.add; exact resize_w _ _ _
  have hfwf : (bias sp X).fraction.Wf := by
    unfold bias BV.extractbits BV.Wf; simp only []; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hewf : (bias sp X).exponent.Wf := by
    unfold bias; simp only []
    split
    · exact BV.wf_ofNat _ _
    · unfold addBias BV.add BV.Wf; simp only [resize_w]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨hw, hd⟩ := pack_spec sp (bias sp X) hfw hew hfwf hewf
  refine ⟨by rw [hrd]; exact hw, fun hn => ?_, fun hn hi => ?_⟩
  · rw [hrd, hd, hbn, he1, hn]; simp
  · rw [hrd, hd, hbn, hbi, hbs, he1, hn, he2]
    have : X.infinity = true := he3 hi
    simp [this]


/-! ### The specification -/

/-- IEEE 754 §6.3 and §6.1: the exact sum of two exact values, before rounding.  `negZero` says
whether an exact zero sum of operands of opposite signs is `-0` (roundTowardNegative) or `+0`.
Finite values are `(-1)^s * M * 2^X`; the sum is given in the smaller unit. -/
def addXSpec (negZero : Bool) : XVal → XVal → XVal
  | .nan, _ => .nan
  | .inf _, .nan => .nan
  | .fin _ _ _, .nan => .nan
  | .inf s, .inf t => if s = t then .inf s else .nan
  | .inf s, .fin _ _ _ => .inf s
  | .fin _ _ _, .inf t => .inf t
  | .fin s M X, .fin t N Y =>
    let m := min X Y
    let v : Int := FVal.signedMag s (M * 2 ^ (X - m).toNat) + FVal.signedMag t (N * 2 ^ (Y - m).toNat)
    if v = 0 then .fin (if s = t then s else negZero) 0 m else .fin (decide (v < 0)) v.natAbs m

theorem addSub_hfit (u : UFloat) (hfw : u.fraction.w = sp.f + 6) (hex1 : 1 ≤ u.exponent.w)
    (wfe : u.exponent.Wf) (E : Int) (hE : u.exponent.toInt = E + 2)
    (hlo : 1 - (sp.bias : Int) ≤ E) :
    -(2 ^ (rounderExt sp u - 1) : Int) ≤ u.exponent.toInt - ((u.fraction.w : Int) - 1) := by
  obtain ⟨-, -, hw3, -⟩ := rounderEx0_spec sp u hex1 wfe
  have hext : (rounderEx0 sp u).w + 1 ≤ rounderExt sp u := Nat.le_max_right _ _
  have he := sp.he
  have hab := addressBits_spec sp.f
  have hW1 : 2 ^ (sp.e + 1) ≤ 2 ^ (rounderExt sp u - 1) :=
    Nat.pow_le_pow_right (by decide) (by have := Nat.le_max_right (addressBits sp.f) sp.e; omega)
  have hW2 : 2 ^ (addressBits sp.f + 1) ≤ 2 ^ (rounderExt sp u - 1) :=
    Nat.pow_le_pow_right (by decide) (by have := Nat.le_max_left (addressBits sp.f) sp.e; omega)
  have hb : sp.bias + 1 = 2 ^ (sp.e - 1) := by
    obtain ⟨k, hk⟩ : ∃ k, sp.e = k + 1 := ⟨sp.e - 1, by omega⟩
    exact bias_k sp k hk |>.trans (by rw [hk]; rfl)
  have e1 : 2 ^ (sp.e + 1) = 4 * 2 ^ (sp.e - 1) := by
    rw [show sp.e + 1 = (sp.e - 1) + 2 by omega, Nat.pow_add]; omega
  have e2 : 2 ^ (addressBits sp.f + 1) = 2 * 2 ^ addressBits sp.f := by rw [Nat.pow_succ']
  have hA2 : 2 ≤ 2 ^ (sp.e - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (sp.e - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  rw [hfw, hE]
  have : (2 ^ (rounderExt sp u - 1) : Int) = ((2 ^ (rounderExt sp u - 1) : Nat) : Int) := by
    push_cast; rfl
  rw [this]
  have h' : sp.bias + sp.f + 2 ≤ 2 ^ (rounderExt sp u - 1) := by omega
  omega


theorem addSubQ_lt (P d n : Nat) (hP : P < 2 ^ n) (hn : 1 ≤ n) : addSubQ P d < 2 ^ n := by
  unfold addSubQ
  apply Nat.or_lt_two_pow
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hP
  · cases decide (P % 2 ^ d ≠ 0) <;> simp <;> omega

theorem addXSpec_fin_comm (z : Bool) (s t : Bool) (M N : Nat) (X Y : Int) :
    addXSpec z (.fin s M X) (.fin t N Y) = addXSpec z (.fin t N Y) (.fin s M X) := by
  simp only [addXSpec]
  have h1 : min X Y = min Y X := Int.min_comm X Y
  have h2 : FVal.signedMag s (M * 2 ^ (X - min X Y).toNat) + FVal.signedMag t (N * 2 ^ (Y - min X Y).toNat) =
      FVal.signedMag t (N * 2 ^ (Y - min Y X).toNat) + FVal.signedMag s (M * 2 ^ (X - min Y X).toNat) := by
    rw [h1]; exact Int.add_comm _ _
  rw [h1] at *
  rw [h2]
  have h3 : (s = t) ↔ (t = s) := ⟨Eq.symm, Eq.symm⟩
  by_cases hv : FVal.signedMag t (N * 2 ^ (Y - min Y X).toNat) + FVal.signedMag s (M * 2 ^ (X - min Y X).toNat) = 0
  · simp only [hv, ite_true]
    by_cases hst : s = t
    · subst hst; simp
    · have : ¬ t = s := fun h => hst h.symm
      simp [hst, this]
  · simp only [hv, ite_false]

/-- The arithmetic of `add_sub` for two finite operands, the one with the larger exponent
first. -/
theorem addSub_finite_core (b : RMBits) (rm : RM) (hb : b.Denotes rm) (r uA uB : UFloat)
    (hA : AddSubOk sp uA) (hB : AddSubOk sp uB) (hnA : uA.NaN = false) (hiA : uA.infinity = false)
    (hnB : uB.NaN = false) (hiB : uB.infinity = false) (Sint : Int) (dt d : Nat)
    (hdt : (dt : Int) = uA.exponent.toInt - uB.exponent.toInt)
    (_hle : uB.exponent.toInt ≤ uA.exponent.toInt) (hd : d = dt ∨ (sp.f + 3 ≤ d ∧ d ≤ dt))
    (hS : Sint = if uA.sign != uB.sign then ((uA.fraction.v * 8 : Nat) : Int) - (addSubQ (uB.fraction.v * 8) d : Nat)
        else ((uA.fraction.v * 8 : Nat) : Int) + (addSubQ (uB.fraction.v * 8) d : Nat))
    (hfr : r.fraction = ⟨sp.f + 6, Sint.natAbs⟩) (hexw : r.exponent.w = sp.e + 1)
    (hexwf : r.exponent.Wf) (hext : r.exponent.toInt = uA.exponent.toInt + 2)
    (hNaN : r.NaN = false) (hInf : r.infinity = false)
    (hZero : r.zero = (!(r.infinity || r.NaN) && decide (Sint.natAbs = 0)))
    (hSign : r.sign = (if r.zero then
      (if b.minusInf then uA.sign || uB.sign else uA.sign && uB.sign)
      else (uA.sign != decide (Sint < 0)))) :
    (rounder sp b r).w = sp.width ∧
    dec sp (rounder sp b r) =
      roundValC sp rm (addXSpec (decide (rm = .minusInf)) (ufVal uA) (ufVal uB)) := by
  obtain ⟨hfwA, hfwfA, hewA, hewfA, hfinA⟩ := hA
  obtain ⟨hfwB, hfwfB, hewB, hewfB, hfinB⟩ := hB
  obtain ⟨hloA, hidA⟩ := hfinA hnA hiA
  obtain ⟨hloB, -⟩ := hfinB hnB hiB
  have hfw6 : r.fraction.w = sp.f + 6 := by rw [hfr]
  have hex1 : 1 ≤ r.exponent.w := by omega
  -- the sum is below `2^(f+6)`
  have hQ := addSubQ_lt (uB.fraction.v * 8) d (sp.f + 4) (by
    obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ sp.f := ⟨_, rfl⟩
    have e1 : 2 ^ (sp.f + 1) = 2 * a := by rw [ha, Nat.pow_succ']
    have e4 : 2 ^ (sp.f + 4) = 16 * a := by rw [ha, Nat.pow_add]; omega
    omega) (by omega)
  have hwff : r.fraction.Wf := by
    rw [hfr]; show Sint.natAbs < 2 ^ (sp.f + 6)
    obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ sp.f := ⟨_, rfl⟩
    have e1 : 2 ^ (sp.f + 1) = 2 * a := by rw [ha, Nat.pow_succ']
    have e4 : 2 ^ (sp.f + 4) = 16 * a := by rw [ha, Nat.pow_add]; omega
    have e6 : 2 ^ (sp.f + 6) = 64 * a := by rw [ha, Nat.pow_add]; omega
    rw [hS]
    cases (uA.sign != uB.sign) <;> simp <;> omega
  obtain ⟨hw, hdec⟩ := rounder_spec sp b rm hb r (by omega) hwff hex1 hexwf
    (addSub_hfit sp r hfw6 hex1 hexwf uA.exponent.toInt hext hloA)
  refine ⟨hw, ?_⟩
  rw [hdec]
  -- the values
  have hvr : ufVal r = XVal.fin r.sign Sint.natAbs (uA.exponent.toInt - sp.f - 3) := by
    unfold ufVal
    rw [hNaN, hInf]
    simp only [Bool.false_eq_true, ite_false, hfr, hext]
    congr 1
    push_cast; omega
  have hvA : ufVal uA = XVal.fin uA.sign uA.fraction.v (uA.exponent.toInt - sp.f) := by
    unfold ufVal
    rw [hnA, hiA]
    simp only [Bool.false_eq_true, ite_false, hfwA]
    rw [show ((sp.f + 1 : Nat) : Int) - 1 = sp.f by omega]
  have hvB : ufVal uB = XVal.fin uB.sign uB.fraction.v (uB.exponent.toInt - sp.f) := by
    unfold ufVal
    rw [hnB, hiB]
    simp only [Bool.false_eq_true, ite_false, hfwB]
    rw [show ((sp.f + 1 : Nat) : Int) - 1 = sp.f by omega]
  obtain ⟨v, hvdef⟩ : ∃ v : Int, v = FVal.signedMag uA.sign (uA.fraction.v * 2 ^ dt) +
      FVal.signedMag uB.sign uB.fraction.v := ⟨_, rfl⟩
  obtain ⟨hcore1, hcore2⟩ := addSub_core sp rm uA.sign uB.sign uA.fraction.v uB.fraction.v dt d
    (uB.exponent.toInt - sp.f) hfwfA hfwfB hd (fun h => hidA (by omega)) Sint v hS hvdef
  have hm : min (uA.exponent.toInt - sp.f) (uB.exponent.toInt - sp.f) = uB.exponent.toInt - sp.f :=
    Int.min_eq_right (by omega)
  have e1 : (uA.exponent.toInt - sp.f - (uB.exponent.toInt - sp.f)).toNat = dt := by omega
  have e2 : (uB.exponent.toInt - sp.f - (uB.exponent.toInt - sp.f)).toNat = 0 := by omega
  rw [hvr, hvA, hvB]
  simp only [addXSpec, hm, e1, e2, Nat.pow_zero, Nat.mul_one]
  obtain ⟨hbe, hbz, hbp, hbm, hba⟩ := hb
  rw [← hvdef]
  by_cases hv : v = 0
  · have hS0 : Sint = 0 := hcore1.mpr hv
    have hz : r.zero = true := by rw [hZero, hNaN, hInf, hS0]; simp
    have hsg : r.sign = (if uA.sign = uB.sign then uA.sign else decide (rm = .minusInf)) := by
      rw [hSign, hz, hbm]
      cases uA.sign <;> cases uB.sign <;> simp
    simp only [hv, ite_true, hS0, hsg]
    simp [roundValC, roundMag]
  · obtain ⟨hs1, hs2⟩ := hcore2 hv
    have hSne : Sint ≠ 0 := fun h => hv (hcore1.mp h)
    have hz : r.zero = false := by
      rw [hZero, hNaN, hInf]; simp [hSne]
    have hsg : r.sign = decide (v < 0) := by
      rw [hSign, hz]; simpa using hs1.symm
    simp only [hv, ite_false]
    rw [hsg]
    have hx : uB.exponent.toInt - sp.f + dt - 3 = uA.exponent.toInt - sp.f - 3 := by omega
    have hs2' : roundMag sp rm (decide (v < 0)) Sint.natAbs (uA.exponent.toInt - sp.f - 3) =
        roundMag sp rm (decide (v < 0)) v.natAbs (uB.exponent.toInt - sp.f) := by
      rw [hs2, hx]
    simp only [roundValC, hs2']


theorem addSub_bne_comm (a b : Bool) : (a != b) = (b != a) := by cases a <;> cases b <;> rfl

theorem addXSpec_nan (z : Bool) (u1 u2 : UFloat)
    (h : ((u1.infinity && u2.infinity && (u1.sign != u2.sign)) || (u1.NaN || u2.NaN)) = true) :
    addXSpec z (ufVal u1) (ufVal u2) = .nan := by
  unfold ufVal
  cases hn1 : u1.NaN <;> cases hn2 : u2.NaN <;> cases hi1 : u1.infinity <;> cases hi2 : u2.infinity <;>
    simp [hn1, hn2, hi1, hi2] at h ⊢ <;> simp [addXSpec] <;>
    (cases hs1 : u1.sign <;> cases hs2 : u2.sign <;> simp [hs1, hs2] at h ⊢)

theorem addXSpec_inf (z : Bool) (u1 u2 : UFloat) (hn1 : u1.NaN = false) (hn2 : u2.NaN = false)
    (hnn : ¬ ((u1.infinity && u2.infinity && (u1.sign != u2.sign)) || (u1.NaN || u2.NaN)) = true)
    (hi : (u1.infinity || u2.infinity) = true) :
    addXSpec z (ufVal u1) (ufVal u2) = .inf (if u1.infinity then u1.sign else u2.sign) := by
  unfold ufVal
  cases hi1 : u1.infinity <;> cases hi2 : u2.infinity <;>
    simp [hn1, hn2, hi1, hi2] at hnn hi ⊢ <;> simp [addXSpec] <;>
    (cases hs1 : u1.sign <;> cases hs2 : u2.sign <;> simp [hs1, hs2] at hnn ⊢)


/-- `add_sub` after the unpacking, for unpacked operands of the shape `unpack` produces. -/
theorem addSubUFloat_spec (b : RMBits) (rm : RM) (hb : b.Denotes rm) (u1 u2 : UFloat)
    (h1 : AddSubOk sp u1) (h2 : AddSubOk sp u2)
    (hlim : sp.f + 3 < 2 ^ addressBits (sp.f + 3) ∨ sp.e ≤ addressBits (sp.f + 3)) :
    (rounder sp b (addSubUFloat sp u1 u2 b)).w = sp.width ∧
    dec sp (rounder sp b (addSubUFloat sp u1 u2 b)) =
      roundValC sp rm (addXSpec (decide (rm = .minusInf)) (ufVal u1) (ufVal u2)) := by
  obtain ⟨sw, uA, uB, Sint, dt, d, hsw, huA, huB, hdt, hle, hd, hS, hfr, hexw, hexwf, hext, hNaN,
    hInf, hZero, hSign⟩ := addSubUFloat_fields sp u1 u2 b h1 h2 hlim
  generalize addSubUFloat sp u1 u2 b = r at *
  by_cases hn : r.NaN = true
  · obtain ⟨hw, hd1, -⟩ := addSub_rounder_nonfinite sp b r
    refine ⟨hw, ?_⟩
    rw [hd1 hn, addXSpec_nan _ u1 u2 (hNaN ▸ hn)]
    rfl
  · have hn' : r.NaN = false := by simpa using hn
    by_cases hi : r.infinity = true
    · obtain ⟨hw, -, hd2⟩ := addSub_rounder_nonfinite sp b r
      refine ⟨hw, ?_⟩
      rw [hd2 hn' hi]
      have hnn : ¬ ((u1.infinity && u2.infinity && (u1.sign != u2.sign)) || (u1.NaN || u2.NaN)) = true := by
        rw [← hNaN]; exact hn
      have hn1 : u1.NaN = false := by simp at hnn; simp [hnn.2.1]
      have hn2 : u2.NaN = false := by simp at hnn; simp [hnn.2.2]
      rw [addXSpec_inf _ u1 u2 hn1 hn2 hnn (by rw [hInf, hn'] at hi; simpa using hi)]
      rw [hSign, hi]
      rfl
    · have hi' : r.infinity = false := by simpa using hi
      rw [hn'] at hNaN
      rw [hi', hn'] at hInf
      have hfl : u1.NaN = false ∧ u2.NaN = false ∧ u1.infinity = false ∧ u2.infinity = false := by
        cases a : u1.NaN <;> cases b' : u2.NaN <;> cases c : u1.infinity <;> cases d' : u2.infinity <;>
          simp [a, b', c, d'] at hNaN hInf ⊢
      obtain ⟨hn1, hn2, hi1, hi2⟩ := hfl
      have hSign' : r.sign = (if r.zero then
          (if b.minusInf then uA.sign || uB.sign else uA.sign && uB.sign)
          else (uA.sign != decide (Sint < 0))) := by
        rw [hSign, hi']
        cases sw
        · rw [huA, huB]; simp
        · rw [huA, huB]; simp [Bool.or_comm, Bool.and_comm]
      cases sw
      · have hA : uA = u1 := by rw [huA]; rfl
        have hB : uB = u2 := by rw [huB]; rfl
        subst hA hB
        exact addSub_finite_core sp b rm hb r uA uB h1 h2 hn1 hi1 hn2 hi2 Sint dt d hdt hle hd hS hfr
          hexw hexwf hext hn' hi' hZero hSign'
      · have hA : uA = u2 := by rw [huA]; rfl
        have hB : uB = u1 := by rw [huB]; rfl
        rw [hA] at hdt hle hS hSign' hext
        rw [hB] at hdt hle hS hSign'
        have hu1 : ufVal u1 = .fin u1.sign u1.fraction.v (u1.exponent.toInt - ((u1.fraction.w : Int) - 1)) := by
          unfold ufVal; simp [hn1, hi1]
        have hu2 : ufVal u2 = .fin u2.sign u2.fraction.v (u2.exponent.toInt - ((u2.fraction.w : Int) - 1)) := by
          unfold ufVal; simp [hn2, hi2]
        rw [hu1, hu2, addXSpec_fin_comm, ← hu1, ← hu2]
        exact addSub_finite_core sp b rm hb r u2 u1 h2 h1 hn2 hi2 hn1 hi1 Sint dt d hdt hle hd
          (by rw [hS, addSub_bne_comm]) hfr hexw hexwf hext hn' hi' hZero hSign'


/-! ### The unit of the exact value does not matter -/

/-- The same exact value, written with `2^a` times the magnitude in a unit `2^a` finer. -/
def scaleX : XVal → Nat → XVal
  | .nan, _ => .nan
  | .inf s, _ => .inf s
  | .fin s M X, a => .fin s (M * 2 ^ a) (X - a)

/-- The sum of two exact values is rounded the same whichever unit they are written in. -/
theorem addXSpec_scale (rm : RM) (z : Bool) (x y : XVal) (a b : Nat) :
    roundValC sp rm (addXSpec z (scaleX x a) (scaleX y b)) = roundValC sp rm (addXSpec z x y) := by
  cases x with
  | nan => simp [scaleX, addXSpec]
  | inf s =>
    cases y with
    | nan => simp [scaleX, addXSpec]
    | inf t => simp [scaleX, addXSpec]
    | fin t N Y => simp [scaleX, addXSpec]
  | fin s M X =>
    cases y with
    | nan => simp [scaleX, addXSpec]
    | inf t => simp [scaleX, addXSpec]
    | fin t N Y =>
      simp only [scaleX, addXSpec]
      obtain ⟨m, hm⟩ : ∃ m, m = min X Y := ⟨_, rfl⟩
      obtain ⟨m', hm'⟩ : ∃ m', m' = min (X - a) (Y - b) := ⟨_, rfl⟩
      rw [← hm, ← hm']
      obtain ⟨c, hc⟩ : ∃ c : Nat, (c : Int) = m - m' := ⟨(m - m').toNat, by omega⟩
      have hv : FVal.signedMag s (M * 2 ^ a * 2 ^ (X - a - m').toNat) +
          FVal.signedMag t (N * 2 ^ b * 2 ^ (Y - b - m').toNat) =
          (FVal.signedMag s (M * 2 ^ (X - m).toNat) + FVal.signedMag t (N * 2 ^ (Y - m).toNat)) * 2 ^ c := by
        have e1 : M * 2 ^ a * 2 ^ (X - a - m').toNat = M * 2 ^ (X - m).toNat * 2 ^ c := by
          rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega
        have e2 : N * 2 ^ b * 2 ^ (Y - b - m').toNat = N * 2 ^ (Y - m).toNat * 2 ^ c := by
          rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega
        rw [e1, e2]
        unfold FVal.signedMag
        cases s <;> cases t <;> simp [Int.add_mul, Int.neg_mul]
      rw [hv]
      generalize FVal.signedMag s (M * 2 ^ (X - m).toNat) + FVal.signedMag t (N * 2 ^ (Y - m).toNat) = v
      have hP : (0 : Int) < (2 : Int) ^ c := by exact_mod_cast Nat.two_pow_pos c
      by_cases h0 : v = 0
      · subst h0; simp [roundValC, roundMag]
      · have hne : v * (2 : Int) ^ c ≠ 0 := by
          intro h; exact h0 ((Int.mul_eq_zero.mp h).resolve_right (by omega))
        have hsg : decide (v * (2 : Int) ^ c < 0) = decide (v < 0) := by
          rcases Int.lt_or_le v 0 with h | h
          · have : v * (2 : Int) ^ c < 0 := Int.mul_neg_of_neg_of_pos h hP
            simp [h, this]
          · have : 0 ≤ v * (2 : Int) ^ c := Int.mul_nonneg h (Int.le_of_lt hP)
            simp [Int.not_lt.mpr h, Int.not_lt.mpr this]
        have habs : (v * (2 : Int) ^ c).natAbs = v.natAbs * 2 ^ c := by
          rw [Int.natAbs_mul]; simp
        simp only [hne, h0, ite_false, hsg, habs, roundValC]
        have := addSub_scale sp rm (decide (v < 0)) v.natAbs c m (by omega)
        have hx : m - c = m' := by omega
        rw [hx] at this
        rw [this]


/-! ### `add_sub` is IEEE addition and subtraction -/

/-- Negation of an exact value (the sign flips, also of an infinity). -/
def addSubFlip : XVal → XVal
  | .nan => .nan
  | .inf s => .inf (!s)
  | .fin s M X => .fin (!s) M X

/-- IEEE 754 `a + b` (`sub = false`) and `a - b` (`sub = true`) before rounding: the exact
result of §6.3 and §6.1, in the mode `rm` (which decides the sign of an exact zero). -/
def addSubSpec (rm : RM) (sub : Bool) (a b : FVal) : XVal :=
  addXSpec (decide (rm = .minusInf)) (a.toX sp) ((if sub then b.neg else b).toX sp)

theorem addSub_ufVal_flip (u : UFloat) : ufVal { u with sign := !u.sign } = addSubFlip (ufVal u) := by
  unfold ufVal
  cases u.NaN <;> cases u.infinity <;> simp [addSubFlip]

theorem addSub_scaleX_flip (x : XVal) (a : Nat) : scaleX (addSubFlip x) a = addSubFlip (scaleX x a) := by
  cases x <;> simp [scaleX, addSubFlip]

theorem addSub_toX_neg (d : FVal) : (d.neg).toX sp = addSubFlip (d.toX sp) := by
  cases d <;> simp [FVal.neg, FVal.toX, addSubFlip]

theorem addSub_okflip (u : UFloat) (h : AddSubOk sp u) : AddSubOk sp { u with sign := !u.sign } :=
  ⟨h.fw, h.fwf, h.ew, h.ewf, h.fin⟩

/-- An operand's exact value is that of its unpacked float, up to the unit. -/
theorem addSub_unpack_scale (x : BV) (hx : x.w = sp.width) :
    ∃ a : Nat, (dec sp x).toX sp = scaleX (ufVal (unpack sp x)) a := by
  obtain ⟨hnan, hinf, -, -⟩ := unpack_flags sp x hx
  have hsame := unpack_spec sp x hx
  cases hd : dec sp x with
  | nan =>
    refine ⟨0, ?_⟩
    have : (unpack sp x).NaN = true := by rw [hnan, hd]; rfl
    simp [ufVal, this, scaleX, FVal.toX]
  | inf s =>
    refine ⟨0, ?_⟩
    have h1 : (unpack sp x).NaN = false := by rw [hnan, hd]; rfl
    have h2 : (unpack sp x).infinity = true := by rw [hinf, hd]; rfl
    rw [hd] at hsame
    simp only [ufVal, h1, h2, Bool.false_eq_true, ite_false, ite_true, FVal.toX, XVal.Same] at hsame ⊢
    simp [scaleX, hsame]
  | fin s N =>
    obtain ⟨k, hsg, hfw, -, hN, hE, -⟩ := addSub_unpack_fin sp x hx s N hd
    refine ⟨k, ?_⟩
    have h1 : (unpack sp x).NaN = false := by rw [hnan, hd]; rfl
    have h2 : (unpack sp x).infinity = false := by rw [hinf, hd]; rfl
    simp only [ufVal, h1, h2, Bool.false_eq_true, ite_false, FVal.toX, scaleX, hsg, hfw]
    rw [hN, hE]
    congr 1
    have : sp.qmin = 1 - (sp.bias : Int) - sp.f := rfl
    push_cast
    omega

/-- **`add_sub` is IEEE 754 addition and subtraction.**  For operands of `sp.width` bits that
denote `a` and `b`, a rounding-mode operand of at least three bits that holds the code of
`rmode`, and a format in which the alignment distance is not clamped too early (`hlim`, finding
G3 of `AUDIT.md`), `add_sub(sub, x, y, rm)` decodes to the rounding (`roundValC`: IEEE rounding,
except for the overflow rule of finding G1) of the exact `a + b` or `a - b` of `addSubSpec`:
NaN propagates, `inf - inf` is NaN, an exact zero sum is `+0` (`-0` in roundTowardNegative),
except that `x + x` and `x - (-x)` keep the sign of `x`. -/
theorem addSub_spec (sub : Bool) (x y rm : BV) (rmode : RM) (hx : x.w = sp.width)
    (hy : y.w = sp.width) (hrm3 : 3 ≤ rm.w) (hrm : rm = ⟨rm.w, rmCode rmode⟩)
    (hlim : sp.f + 3 < 2 ^ addressBits (sp.f + 3) ∨ sp.e ≤ addressBits (sp.f + 3)) :
    (addSub sp sub x y rm).w = sp.width ∧
    dec sp (addSub sp sub x y rm) =
      roundValC sp rmode (addSubSpec sp rmode sub (dec sp x) (dec sp y)) := by
  have hb : (RMBits.get rm).Denotes rmode := by
    rw [hrm]; exact rmBits_get rmode rm.w hrm3
  have hok1 := addSub_unpack_ok sp x hx
  have hok2 := addSub_unpack_ok sp y hy
  obtain ⟨a, ha⟩ := addSub_unpack_scale sp x hx
  obtain ⟨c, hc⟩ := addSub_unpack_scale sp y hy
  unfold addSub addSubUnpacked
  cases sub
  · obtain ⟨hw, hd⟩ := addSubUFloat_spec sp (RMBits.get rm) rmode hb (unpack sp x) (unpack sp y) hok1
      hok2 hlim
    refine ⟨hw, ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    rw [hd]
    simp only [addSubSpec, Bool.false_eq_true, ite_false]
    rw [ha, hc, addXSpec_scale]
  · obtain ⟨hw, hd⟩ := addSubUFloat_spec sp (RMBits.get rm) rmode hb (unpack sp x)
      { unpack sp y with sign := !(unpack sp y).sign } hok1 (addSub_okflip sp _ hok2) hlim
    refine ⟨hw, ?_⟩
    simp only [ite_true]
    rw [hd]
    simp only [addSubSpec, ite_true]
    rw [addSub_toX_neg, hc, ha, ← addSub_scaleX_flip, addXSpec_scale, addSub_ufVal_flip]


/-! ### Finding G3: the clamped distance of `limit_distance` -/

/-- The format with 4 exponent bits and 5 fraction bits (`__CPROVER_floatbv[10][5]`), where
`f + 3 = 8 = 2^3` and the exponent is wider than `address_bits (f + 3) = 3`. -/
def addSubFmt45 : FSpec := ⟨5, 4, by decide, by decide⟩

/-- In that format the hypothesis `hlim` of `addSub_spec` fails. -/
theorem addSub_fmt45_not_hlim :
    ¬ (addSubFmt45.f + 3 < 2 ^ addressBits (addSubFmt45.f + 3) ∨
      addSubFmt45.e ≤ addressBits (addSubFmt45.f + 3)) := by
  decide +kernel

/-- Finding G3: `limit_distance` clamps the shift distance to `2^nb - 1`, which is `f + 2` when
`f + 3 = 2^nb`, one short of the `f + 3` the alignment needs.  In the format above,
`128 + (-0.984375)` in round-to-nearest-even (`x = 0b0_1110_00000`, `y = 0b1_0110_11111`) is
`126`; the exact sum `127.015625` rounds to `128`. -/
theorem addSub_G3 :
    dec addSubFmt45 (addSub addSubFmt45 false ⟨10, 448⟩ ⟨10, 735⟩ ⟨3, 0⟩) ≠
      roundValC addSubFmt45 .even
        (addSubSpec addSubFmt45 .even false (dec addSubFmt45 ⟨10, 448⟩) (dec addSubFmt45 ⟨10, 735⟩)) := by
  decide +kernel


/-! ### The specification says what IEEE 754 says (sanity checks) -/

theorem addSubSpec_nan_left (rm : RM) (sub : Bool) (b : FVal) :
    addSubSpec sp rm sub .nan b = .nan := by
  simp [addSubSpec, FVal.toX, addXSpec]

theorem addSubSpec_nan_right (rm : RM) (sub : Bool) (a : FVal) :
    addSubSpec sp rm sub a .nan = .nan := by
  cases a <;> cases sub <;> simp [addSubSpec, FVal.toX, FVal.neg, addXSpec]

/-- `inf - inf` is NaN. -/
theorem addSubSpec_inf_sub_inf (rm : RM) (s : Bool) :
    addSubSpec sp rm true (.inf s) (.inf s) = .nan := by
  cases s <;> simp [addSubSpec, FVal.toX, FVal.neg, addXSpec]

/-- `inf + inf` of equal signs is that infinity. -/
theorem addSubSpec_inf_add_inf (rm : RM) (s : Bool) :
    addSubSpec sp rm false (.inf s) (.inf s) = .inf s := by
  simp [addSubSpec, FVal.toX, addXSpec]

/-- `x - x` is `+0`, and `-0` in roundTowardNegative. -/
theorem addSubSpec_sub_self (rm : RM) (s : Bool) (N : Nat) :
    addSubSpec sp rm true (.fin s N) (.fin s N) = .fin (decide (rm = .minusInf)) 0 sp.qmin := by
  cases s <;> simp [addSubSpec, FVal.toX, FVal.neg, addXSpec, FVal.signedMag] <;>
    (intro h; exfalso; omega)

/-- `x + (-x)` is `+0`, and `-0` in roundTowardNegative. -/
theorem addSubSpec_add_neg (rm : RM) (s : Bool) (N : Nat) :
    addSubSpec sp rm false (.fin s N) (.fin (!s) N) = .fin (decide (rm = .minusInf)) 0 sp.qmin := by
  cases s <;> simp [addSubSpec, FVal.toX, addXSpec, FVal.signedMag] <;>
    (intro h; exfalso; omega)

/-- A zero sum of two zeros of the same sign keeps the sign (`-0 + -0 = -0`, `+0 - -0 = +0`). -/
theorem addSubSpec_zero_same_sign (rm : RM) (s : Bool) :
    addSubSpec sp rm false (.fin s 0) (.fin s 0) = .fin s 0 sp.qmin ∧
    addSubSpec sp rm true (.fin s 0) (.fin (!s) 0) = .fin s 0 sp.qmin := by
  cases s <;> simp [addSubSpec, FVal.toX, FVal.neg, addXSpec, FVal.signedMag]

end FloatBv
