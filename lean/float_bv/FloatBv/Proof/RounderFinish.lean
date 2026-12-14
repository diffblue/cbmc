/-
Module: `pack`, `bias` and `round_exponent` of `float_bvt`

`pack` stitches sign, exponent and fraction fields together (NaN and
infinity override them), `bias` strips the hidden bit and biases the
exponent, and `round_exponent` turns an exponent that is too large into an
infinity or the largest finite value.
-/

import FloatBv.Proof.RounderRound

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

theorem split3 (s ex fr f e : Nat) (hs : s ≤ 1) (he : ex < 2 ^ e) (hf : fr < 2 ^ f) :
    let v := s * 2 ^ (e + f) + (ex * 2 ^ f + fr)
    v % 2 ^ f = fr ∧ v / 2 ^ f % 2 ^ e = ex ∧ v / 2 ^ (f + e) % 2 = s := by
  intro v
  have hP := Nat.two_pow_pos f
  have hQ := Nat.two_pow_pos e
  have hv : v = (s * 2 ^ e + ex) * 2 ^ f + fr := by
    show s * 2 ^ (e + f) + (ex * 2 ^ f + fr) = _
    rw [Nat.pow_add, Nat.add_mul, Nat.mul_assoc]; omega
  have h1 : v % 2 ^ f = fr := by
    rw [hv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hf]
  have h2 : v / 2 ^ f = s * 2 ^ e + ex := by
    rw [hv, Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hf, Nat.zero_add]
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]
  · rw [show f + e = e + f by omega, Nat.pow_add, Nat.mul_comm, ← Nat.div_div_eq_div_mul, h2,
      Nat.add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt he, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega)]

theorem ofInt_neg_one_v (e : Nat) : (BV.ofInt e (-1)).v = 2 ^ e - 1 := by
  unfold BV.ofInt
  simp only []
  have hp := Nat.two_pow_pos e
  have hI : (((2 ^ e : Nat)) : Int) ≥ 1 := by omega
  have : (-1 : Int) % ((2 ^ e : Nat) : Int) = ((2 ^ e : Nat) : Int) - 1 := by
    rw [← Int.add_emod_right (-1) ((2 ^ e : Nat) : Int)]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [this]
  omega

theorem dec_concat (s : Bool) (ex fr : BV) (hf : fr.w = sp.f) (he : ex.w = sp.e) (wff : fr.Wf)
    (wfe : ex.Wf) :
    (BV.concatList [BV.ofBool s, ex, fr]).w = sp.width ∧
    dec sp (BV.concatList [BV.ofBool s, ex, fr]) =
      if ex.v = sp.maxExp then (if fr.v = 0 then FVal.inf s else FVal.nan)
      else FVal.fin s (scaledMag sp.f ex.v fr.v) := by
  have hw : (BV.concatList [BV.ofBool s, ex, fr]).w = sp.width := by
    show 1 + (ex.w + fr.w) = _
    unfold FSpec.width; omega
  refine ⟨hw, ?_⟩
  have hdec := dec_eq sp _ hw
  have hexw : ex.v < 2 ^ sp.e := by have := wfe; unfold BV.Wf at this; rwa [he] at this
  have hfrw : fr.v < 2 ^ sp.f := by have := wff; unfold BV.Wf at this; rwa [hf] at this
  have hsp := split3 s.toNat ex.v fr.v sp.f sp.e (by cases s <;> simp) hexw hfrw
  have hv : (BV.concatList [BV.ofBool s, ex, fr]).v =
      s.toNat * 2 ^ (sp.e + sp.f) + (ex.v * 2 ^ sp.f + fr.v) := by
    show s.toNat * 2 ^ (ex.w + fr.w) + (ex.v * 2 ^ fr.w + fr.v) = _
    rw [he, hf]
  have hfld1 : (BV.concatList [BV.ofBool s, ex, fr]).frac sp = fr.v := by
    unfold BV.frac; rw [hv]; exact hsp.1
  have hfld2 : (BV.concatList [BV.ofBool s, ex, fr]).expo sp = ex.v := by
    unfold BV.expo; rw [hv]; exact hsp.2.1
  have hfld3 : (BV.concatList [BV.ofBool s, ex, fr]).sgn sp = s := by
    unfold BV.sgn; rw [hv, hsp.2.2]
    cases s <;> simp
  rw [hdec, hfld1, hfld2, hfld3]

theorem pack_spec (bf : BFloat) (hf : bf.fraction.w = sp.f) (he : bf.exponent.w = sp.e)
    (wff : bf.fraction.Wf) (wfe : bf.exponent.Wf) :
    (pack bf).w = sp.width ∧
    dec sp (pack bf) =
      if bf.NaN then FVal.nan else if bf.infinity then FVal.inf bf.sign
      else if bf.exponent.v = sp.maxExp then (if bf.fraction.v = 0 then FVal.inf bf.sign else FVal.nan)
      else FVal.fin bf.sign (scaledMag sp.f bf.exponent.v bf.fraction.v) := by
  have hf1 : 2 ≤ 2 ^ sp.f := by
    have := sp.hf
    have : 2 ^ 1 ≤ 2 ^ sp.f := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hmax : sp.maxExp = 2 ^ sp.e - 1 := rfl
  have hone : (BV.ofNat sp.f 1).v = 1 := by unfold BV.ofNat; simp only []; exact Nat.mod_eq_of_lt (by omega)
  have hzero : (BV.ofNat sp.f 0).v = 0 := by unfold BV.ofNat; simp
  have hw1 : (BV.ofNat sp.f 1).w = sp.f := rfl
  have hw0 : (BV.ofNat sp.f 0).w = sp.f := rfl
  have wf1 : (BV.ofNat sp.f 1).Wf := BV.wf_ofNat _ _
  have wf0 : (BV.ofNat sp.f 0).Wf := BV.wf_ofNat _ _
  have wfm : (BV.ofInt sp.e (-1)).Wf := BV.wf_ofInt _ _
  have hmw : (BV.ofInt sp.e (-1)).w = sp.e := rfl
  have hmv := ofInt_neg_one_v sp.e
  have hpe := Nat.two_pow_pos sp.e
  unfold pack
  simp only [hf, he]
  cases hn : bf.NaN
  · cases hi : bf.infinity
    · simp only [Bool.false_eq_true, ite_false, Bool.or_self]
      have := dec_concat sp bf.sign bf.exponent bf.fraction hf he wff wfe
      exact this
    · simp only [Bool.false_eq_true, ite_false, Bool.or_true, ite_true]
      have := dec_concat sp bf.sign (BV.ofInt sp.e (-1)) (BV.ofNat sp.f 0)
        rfl rfl wf0 wfm
      refine ⟨this.1, ?_⟩
      rw [this.2]
      simp [hmv, hzero, hmax]
  · simp only [ite_true, Bool.true_or]
    have := dec_concat sp false (BV.ofInt sp.e (-1)) (BV.ofNat sp.f 1)
      rfl rfl wf1 wfm
    refine ⟨this.1, ?_⟩
    rw [this.2]
    simp [hmv, hone, hmax]

theorem resize_self (a : BV) (s : Bool) (wf : a.Wf) : a.resize s a.w = a := by
  obtain ⟨w, v⟩ := a
  have : v < 2 ^ w := wf
  simp only [BV.resize, Nat.le_refl, ite_true, Nat.mod_eq_of_lt this]

theorem emod_trunc (old : BV) (e : Nat) (he : e ≤ old.w) :
    (old.toInt) % ((2 ^ e : Nat) : Int) = (old.v : Int) % ((2 ^ e : Nat) : Int) := by
  have hdvd : ((2 ^ e : Nat) : Int) ∣ ((2 ^ old.w : Nat) : Int) := by
    have : 2 ^ e ∣ 2 ^ old.w := Nat.pow_dvd_pow 2 he
    exact Int.natCast_dvd_natCast.mpr this
  have hm := toInt_emod old
  rw [← Int.emod_emod_of_dvd old.toInt hdvd, hm, Int.emod_emod_of_dvd _ hdvd]

/-- The low `e` bits of a signed number in range of `e` bits keep its value. -/
theorem toInt_trunc (old : BV) (k : Nat) (he : k + 1 ≤ old.w) (y : Int) (hy : old.toInt = y)
    (hlo : -(2 ^ k : Int) ≤ y) (hhi : y < 2 ^ k) :
    (old.extractbits 0 (k + 1)).toInt = y := by
  refine toInt_of_emod k (old.extractbits 0 (k + 1)) rfl (Nat.mod_lt _ (Nat.two_pow_pos _)) y hlo hhi ?_
  have := emod_trunc old (k + 1) he
  rw [hy] at this
  rw [this]
  show (((old.v / 2 ^ 0) % 2 ^ (k + 1) : Nat) : Int) % _ = _
  rw [Nat.pow_zero, Nat.div_one, Int.natCast_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]

/-- The biased exponent field of an exponent in range. -/
theorem expField_eq (old : BV) (e : Nat) (b : Nat) (he : e ≤ old.w)
    (h0 : 0 ≤ old.toInt + b) (h1 : old.toInt + b < 2 ^ e) :
    (old.v % 2 ^ e + b) % 2 ^ e = (old.toInt + b).toNat := by
  have hdvd : ((2 ^ e : Nat) : Int) ∣ ((2 ^ old.w : Nat) : Int) := by
    have : 2 ^ e ∣ 2 ^ old.w := Nat.pow_dvd_pow 2 he
    exact Int.natCast_dvd_natCast.mpr this
  have hm := toInt_emod old
  have hm2 : (old.toInt) % ((2 ^ e : Nat) : Int) = (old.v : Int) % ((2 ^ e : Nat) : Int) := by
    rw [← Int.emod_emod_of_dvd old.toInt hdvd, hm, Int.emod_emod_of_dvd _ hdvd]
  have hI : (((2 ^ e : Nat)) : Int) = 2 ^ e := by push_cast; rfl
  have e1 : (((old.v % 2 ^ e + b) % 2 ^ e : Nat) : Int) = ((old.toInt + b) % ((2 ^ e : Nat) : Int)) := by
    rw [Int.natCast_emod, Int.natCast_add, Int.natCast_emod, Int.add_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _),
      ← Int.add_emod, Int.add_emod old.toInt, hm2, ← Int.add_emod]
  have e2 : ((old.toInt + b) % ((2 ^ e : Nat) : Int)) = old.toInt + b := by
    apply Int.emod_eq_of_lt h0
    rw [hI]; exact h1
  omega

theorem scaledMag_hidden (f E F : Nat) (hE : 1 ≤ E) :
    scaledMag f E F = (2 ^ f + F) * 2 ^ (E - 1) := by
  unfold scaledMag; rw [ite_neg' (by omega)]

theorem maxExp_ge3 : 3 ≤ sp.maxExp := by
  have := sp.he
  have : 2 ^ 2 ≤ 2 ^ sp.e := Nat.pow_le_pow_right (by decide) this
  unfold FSpec.maxExp; omega

theorem bias_lt_pow_e : sp.bias < 2 ^ sp.e := by
  have := bias_lt_pow sp sp.e (Nat.le_refl _)
  omega

theorem bias_pack_spec (v : UFloat) (F : Nat) (hfr : v.fraction = ⟨sp.f + 1, F⟩)
    (hF : F < 2 ^ (sp.f + 1)) (hew : v.exponent.w = sp.e) (wfv : v.exponent.Wf) (Ee : Int)
    (hEe : v.exponent.toInt = Ee)
    (hhid : v.NaN = false → v.infinity = false → 2 ^ sp.f ≤ F →
      1 - (sp.bias : Int) ≤ Ee ∧ Ee ≤ (sp.maxExp : Int) - sp.bias - 1) :
    (pack (bias sp v)).w = sp.width ∧
    dec sp (pack (bias sp v)) =
      if v.NaN then FVal.nan else if v.infinity then FVal.inf v.sign
      else FVal.fin v.sign (if 2 ^ sp.f ≤ F then F * 2 ^ ((Ee + sp.bias - 1).toNat) else F) := by
  have hP := Nat.two_pow_pos sp.f
  have hp1 : 2 ^ (sp.f + 1) = 2 * 2 ^ sp.f := by rw [Nat.pow_succ']
  have hmx := maxExp_ge3 sp
  have hbl := bias_lt_pow_e sp
  have hbit : (v.fraction.extractbit sp.f) = decide (2 ^ sp.f ≤ F) := by
    rw [hfr]
    unfold BV.extractbit
    simp only []
    rw [beq_one_eq_decide]
    exact decide_eq_decide.mpr (msb_iff F sp.f hF)
  have hfrw : (v.fraction.extractbits 0 sp.f) = ⟨sp.f, F % 2 ^ sp.f⟩ := by
    rw [hfr]; unfold BV.extractbits; simp
  have wff : (BV.mk sp.f (F % 2 ^ sp.f)).Wf := Nat.mod_lt _ hP
  have hbf_fr : (bias sp v).fraction = ⟨sp.f, F % 2 ^ sp.f⟩ := by
    unfold bias; exact hfrw
  have hres : v.exponent.resize true sp.e = v.exponent := by
    have := resize_self v.exponent true wfv
    rwa [hew] at this
  have hvw : v.exponent.v < 2 ^ sp.e := by have := wfv; unfold BV.Wf at this; rwa [hew] at this
  have hadd : addBias sp v.exponent = ⟨sp.e, (v.exponent.v + sp.bias) % 2 ^ sp.e⟩ := by
    unfold addBias
    rw [hres]
    unfold BV.add BV.ofNat
    simp only [BV.mk.injEq, hew, true_and]
    rw [Nat.mod_eq_of_lt hbl]
  have hbf_ex : (bias sp v).exponent =
      if 2 ^ sp.f ≤ F then ⟨sp.e, (v.exponent.v + sp.bias) % 2 ^ sp.e⟩ else ⟨sp.e, 0⟩ := by
    unfold bias
    simp only [hbit]
    by_cases h : 2 ^ sp.f ≤ F
    · simp [h, hadd]
    · simp [h, BV.ofNat]
  have hwfe : (bias sp v).exponent.Wf := by
    rw [hbf_ex]
    by_cases h : 2 ^ sp.f ≤ F
    · simp only [h, ite_true]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · simp only [h, ite_false]; exact Nat.two_pow_pos _
  have hps := pack_spec sp (bias sp v) (by rw [hbf_fr]) (by rw [hbf_ex]; split <;> rfl) (by rw [hbf_fr]; exact wff) hwfe
  refine ⟨hps.1, ?_⟩
  rw [hps.2]
  have e1 : (bias sp v).NaN = v.NaN := rfl
  have e2 : (bias sp v).infinity = v.infinity := rfl
  have e3 : (bias sp v).sign = v.sign := rfl
  rw [e1, e2, e3]
  cases hn : v.NaN
  · cases hi : v.infinity
    · simp only [Bool.false_eq_true, ite_false]
      by_cases h : 2 ^ sp.f ≤ F
      · obtain ⟨hlo, hhi⟩ := hhid hn hi h
        have hf1 : (Ee + sp.bias).toNat + 1 ≤ sp.maxExp := by omega
        have hexv : (v.exponent.v + sp.bias) % 2 ^ sp.e = (Ee + sp.bias).toNat := by
          have := expField_eq v.exponent sp.e sp.bias (by omega) (by rw [hEe]; omega)
            (by rw [hEe]
                have hmax : sp.maxExp = 2 ^ sp.e - 1 := rfl
                have hpe := Nat.two_pow_pos sp.e
                have hI : ((2 ^ sp.e : Nat) : Int) = 2 ^ sp.e := by push_cast; rfl
                omega)
          rw [Nat.mod_eq_of_lt hvw, hEe] at this
          exact this
        rw [hbf_ex, hbf_fr]
        simp only [h, ite_true]
        rw [hexv]
        have hne : ¬ (Ee + sp.bias).toNat = sp.maxExp := by omega
        simp only [hne, ite_false]
        rw [scaledMag_hidden _ _ _ (by omega)]
        have hF2 : 2 ^ sp.f + F % 2 ^ sp.f = F := by
          have : F % 2 ^ sp.f = F - 2 ^ sp.f := by
            rw [Nat.mod_eq_sub_mod (by omega)]
            exact Nat.mod_eq_of_lt (by omega)
          omega
        rw [hF2]
        have : (Ee + (sp.bias : Int)).toNat - 1 = (Ee + (sp.bias : Int) - 1).toNat := by omega
        rw [this]
      · rw [hbf_ex, hbf_fr]
        simp only [h, ite_false]
        have hne : ¬ (0 : Nat) = sp.maxExp := by omega
        simp only [hne, ite_false]
        have hFl : F < 2 ^ sp.f := by omega
        rw [Nat.mod_eq_of_lt hFl]
        simp only [scaledMag, ite_true]
    · simp
  · simp

/-- `overflow_to_inf` of `round_exponent` as a function of the mode (finding G1: the
mode `away` is missing). -/
def otiC (rm : RM) (s : Bool) : Bool :=
  decide (rm = .even) || ((decide (rm = .plusInf) && !s) || (decide (rm = .minusInf) && s))

theorem finish_spec (b : RMBits) (rm : RM) (hb : b.Denotes rm) (u : UFloat) (F : Nat)
    (hfr : u.fraction = ⟨sp.f + 1, F⟩) (hF : F < 2 ^ (sp.f + 1))
    (hX : sp.e + 1 ≤ u.exponent.w) (wfx : u.exponent.Wf) (Ed : Int) (hEd : u.exponent.toInt = Ed)
    (hInv : F = 0 ∨ (2 ^ sp.f ≤ F ∧ 1 - (sp.bias : Int) ≤ Ed) ∨
      (F < 2 ^ sp.f ∧ Ed = -(sp.bias : Int))) :
    (pack (bias sp (roundExponent sp b u))).w = sp.width ∧
    dec sp (pack (bias sp (roundExponent sp b u))) =
      if u.NaN then FVal.nan else if u.infinity then FVal.inf u.sign
      else if (sp.maxExp : Int) - sp.bias ≤ Ed ∧ F ≠ 0 then
        (if otiC rm u.sign then FVal.inf u.sign else FVal.fin u.sign sp.maxN)
      else FVal.fin u.sign (if 2 ^ sp.f ≤ F then F * 2 ^ ((Ed + sp.bias - 1).toNat) else F) := by
  have hne : ¬ u.exponent.w = sp.e := by omega
  obtain ⟨sg, inf, z, nan, fr, ex⟩ := u
  simp only [] at hfr hX wfx hEd ⊢
  subst hfr
  unfold roundExponent
  simp only [hne, ite_false]
  have hbl := bias_lt_pow_e sp
  have hmx := maxExp_ge3 sp
  have hmaxdef : sp.maxExp = 2 ^ sp.e - 1 := rfl
  have hbdef : sp.bias = 2 ^ (sp.e - 1) - 1 := rfl
  have hpe1 : 2 ^ sp.e = 2 * 2 ^ (sp.e - 1) := by
    rw [← Nat.pow_succ']; congr 1; have := sp.he; omega
  have hp1 : 2 ^ (sp.e - 1) ≥ 2 := by
    have := sp.he
    have : 2 ^ 1 ≤ 2 ^ (sp.e - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hX2 : sp.e + 1 ≤ ex.w := hX
  obtain ⟨k, hk⟩ : ∃ k, ex.w = k + 1 := ⟨ex.w - 1, by omega⟩
  have hek : sp.e - 1 < k := by have := sp.he; clear hpe1 hp1 hbdef hmaxdef hbl hmx; omega
  have hpk : 2 ^ (sp.e - 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide) hek
  have hI : ((2 ^ k : Nat) : Int) = 2 ^ k := by push_cast; rfl
  have hmaxE : (BV.ofInt ex.w ((sp.maxExp : Int) - sp.bias)).toInt = (sp.maxExp : Int) - sp.bias := by
    rw [hk]; apply toInt_ofInt <;> omega
  have hsge : ex.sge (BV.ofInt ex.w ((sp.maxExp : Int) - sp.bias)) =
      decide ((sp.maxExp : Int) - sp.bias ≤ Ed) := by
    unfold BV.sge; rw [hmaxE, hEd]
  have hoti : (b.even || (b.plusInf && !sg || b.minusInf && sg)) = otiC rm sg := by
    obtain ⟨he, _, hp, hm, _⟩ := hb
    unfold otiC; rw [he, hp, hm]
  rw [hsge, hoti]
  -- the state after round_exponent
  generalize hTdef : (decide ((sp.maxExp : Int) - sp.bias ≤ Ed) && decide (F ≠ 0)) = T
  generalize hOdef : otiC rm sg = O
  have hTc : T = true ↔ ((sp.maxExp : Int) - sp.bias ≤ Ed ∧ F ≠ 0) := by
    rw [← hTdef]; simp only [Bool.and_eq_true, decide_eq_true_eq]
  obtain ⟨k', hk'⟩ : ∃ k', sp.e = k' + 1 := ⟨sp.e - 1, by have := sp.he; omega⟩
  have h2k : 2 ^ (sp.e - 1) = 2 ^ k' := by rw [hk']; rfl
  have hI' : ((2 ^ k' : Nat) : Int) = 2 ^ k' := by push_cast; rfl
  have hmaxN : sp.maxN = (2 ^ (sp.f + 1) - 1) * 2 ^ (sp.maxExp - 2) := by
    unfold FSpec.maxN
    rw [scaledMag_hidden _ _ _ (by omega)]
    have : 2 ^ (sp.f + 1) = 2 * 2 ^ sp.f := by rw [Nat.pow_succ']
    have hP := Nat.two_pow_pos sp.f
    rw [show 2 ^ sp.f + (2 ^ sp.f - 1) = 2 ^ (sp.f + 1) - 1 by omega,
      show sp.maxExp - 1 - 1 = sp.maxExp - 2 by omega]
  by_cases hS : (T && !O) = true
  · have hTt : T = true := by cases T <;> simp_all
    have hOf : O = false := by cases O <;> simp_all
    subst hTt hOf
    simp only [Bool.not_false, Bool.and_self, ite_true, Bool.and_false, Bool.or_false]
    have hn : (sp.maxExp : Int) - (sp.bias + 1) = 2 ^ k' - 1 := by omega
    have hEe : (BV.ofInt sp.e ((sp.maxExp : Int) - (sp.bias + 1))).toInt =
        (sp.maxExp : Int) - (sp.bias + 1) := by
      rw [hk']; apply toInt_ofInt <;> omega
    have hbp := bias_pack_spec sp
      { sign := sg, infinity := inf, zero := z, NaN := nan,
        fraction := ⟨sp.f + 1, 2 ^ (sp.f + 1) - 1⟩,
        exponent := BV.ofInt sp.e ((sp.maxExp : Int) - (sp.bias + 1)) }
      (2 ^ (sp.f + 1) - 1) rfl (by have := Nat.two_pow_pos (sp.f + 1); omega) rfl
      (BV.wf_ofInt _ _) _ hEe
      (fun _ _ _ => by omega)
    refine ⟨hbp.1, hbp.2.trans ?_⟩
    have hP := Nat.two_pow_pos sp.f
    have hp1 : 2 ^ (sp.f + 1) = 2 * 2 ^ sp.f := by rw [Nat.pow_succ']
    have hle : 2 ^ sp.f ≤ 2 ^ (sp.f + 1) - 1 := by omega
    have hcond : (sp.maxExp : Int) - sp.bias ≤ Ed ∧ F ≠ 0 := hTc.mp rfl
    simp only [hle, ite_true, hcond, and_self, ne_eq, not_false_eq_true, Bool.or_false, Bool.and_false]
    simp only [Bool.false_eq_true, ite_false, hmaxN]
    have : ((sp.maxExp : Int) - (sp.bias + 1) + sp.bias - 1).toNat = sp.maxExp - 2 := by omega
    rw [this]
  · have hTO : T = true → O = true := by
      intro hT; cases O <;> simp_all
    simp only [hS, ite_false]
    -- the exponent of a non-overflowing result is the exponent itself
    have hEeEd : (T && O) = false → 2 ^ sp.f ≤ F →
        (ex.extractbits 0 sp.e).toInt = Ed ∧ 1 - (sp.bias : Int) ≤ Ed ∧
          Ed ≤ (sp.maxExp : Int) - sp.bias - 1 := by
      intro hTO' h
      have hTf : T = false := by
        cases hT : T
        · rfl
        · have := hTO hT; simp_all
      have hnc : ¬ ((sp.maxExp : Int) - sp.bias ≤ Ed ∧ F ≠ 0) := fun hh => by
        have := hTc.mpr hh; simp_all
      have hlo : 1 - (sp.bias : Int) ≤ Ed := by
        rcases hInv with h0 | ⟨_, hl⟩ | ⟨hl, _⟩
        · omega
        · exact hl
        · omega
      have hhi : Ed < (sp.maxExp : Int) - sp.bias := by
        by_cases hh : (sp.maxExp : Int) - sp.bias ≤ Ed
        · exact absurd ⟨hh, by omega⟩ hnc
        · omega
      have := toInt_trunc ex k' (by omega) Ed hEd (by omega) (by omega)
      rw [← hk'] at this
      exact ⟨this, hlo, by omega⟩
    have hbp := bias_pack_spec sp
      { sign := sg, infinity := inf || (T && O), zero := z, NaN := nan,
        fraction := ⟨sp.f + 1, F⟩, exponent := ex.extractbits 0 sp.e }
      F rfl hF rfl (Nat.mod_lt _ (Nat.two_pow_pos _)) (ex.extractbits 0 sp.e).toInt rfl
      (fun hn hi h => by
        have hi' : inf = false ∧ (T && O) = false := by simpa using hi
        have := hEeEd hi'.2 h
        rw [this.1]
        exact ⟨this.2.1, this.2.2⟩)
    refine ⟨hbp.1, hbp.2.trans ?_⟩
    cases hn : nan
    · cases hi : inf
      · cases hTOb : (T && O)
        · have hnc : ¬ ((sp.maxExp : Int) - sp.bias ≤ Ed ∧ F ≠ 0) := fun hh => by
            have hT := hTc.mpr hh
            have := hTO hT
            simp_all
          simp only [Bool.or_false, Bool.false_eq_true, ite_false, hnc, and_false]
          by_cases h : 2 ^ sp.f ≤ F
          · have := (hEeEd hTOb h).1
            simp only [h, ite_true, this]
          · simp only [h, ite_false]
        · have hT : T = true := by cases T <;> simp_all
          have hO := hTO hT
          have hc := hTc.mp hT
          simp [hc, hO]
      · simp
    · simp

end FloatBv
