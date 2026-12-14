/-
Module: `round_and_pack` rounds correctly

`roundAndPack_enc`: for every format and rounding mode, `round_and_pack`
(`pack(bias(rounder(src)))`) of an unbiased float returns the pattern of
`roundValCpp` of its exact value: `decodeBv sp σ (roundAndPack …).1 =
roundValCpp sp rm (ufVal σ u)`.  `roundValCpp` is IEEE 754 rounding
(`roundVal`) except for overflow under round-ties-to-away (finding G1,
`roundValCpp_away`).

The statement has the hypotheses `roundAndPack_enc` needs of the caller:

* the literals of the rounding mode denote `rm` (B3);
* `u.fraction` and `u.exponent` are not empty, and the exponent is wide
  enough for its value (`ExpWide`): the subtraction in
  `normalization_shift` does not overflow;
* for the shifts, `std::size_t` has 64 bits and the exponent after
  `normalization_shift` has at most 63 (`SizeOK`).
-/

import Floatbv.Proof.RoundFinal
import Floatbv.Proof.Lengths
import Floatbv.Spec.Unpacked

namespace Floatbv

open Flattening

variable (P : PropIface)

/-- The last three stages. -/
theorem tail_enc (sp : FSpec) {s : P.St} {mb : ModeBits} {u : UFloat}
    (hmb : mb.Below (P.next s)) (hu : HasBelow.below (P.next s) u)
    (hfl : u.fraction.length = sp.f + 1) (hLe : sp.e < u.exponent.length) :
    Encodes P s (pack P sp (bias P sp (roundExponent P sp mb u s).1 (roundExponent P sp mb u s).2).1
        (bias P sp (roundExponent P sp mb u s).1 (roundExponent P sp mb u s).2).2) (fun _ => True)
      (fun σ r => r.length = sp.width ∧
        (u.NaN.eval σ = true → decodeBv sp σ r = FVal.nan) ∧
        (u.NaN.eval σ = false → u.infinity.eval σ = true →
          decodeBv sp σ r = FVal.inf (u.sign.eval σ)) ∧
        ∀ rm, mb.Denotes σ rm → u.NaN.eval σ = false → u.infinity.eval σ = false →
          ((tlOf sp (toNat σ u.fraction) (toInt σ u.exponent) &&
              overflowToInfCpp rm (u.sign.eval σ)) = false →
            finE sp (overflowToInfCpp rm (u.sign.eval σ)) (toNat σ u.fraction)
              (toInt σ u.exponent) (toNat σ u.exponent % 2 ^ sp.e) ≠ sp.maxExp) →
          decodeBv sp σ r = finalVal sp (u.sign.eval σ) (overflowToInfCpp rm (u.sign.eval σ))
            (toNat σ u.fraction) (toInt σ u.exponent) (toNat σ u.exponent % 2 ^ sp.e)) := by
  have hlen := roundExponent_length P sp mb u s hLe
  refine Encodes.bind (roundExponent_enc P sp hmb hu hLe) fun l1 b1 => ?_
  refine Encodes.bind (bias_enc P sp b1 hlen.1 (by rw [hlen.2, hfl])) fun l2 b2 => ?_
  have hbl := bias_length P sp (roundExponent P sp mb u s).1 (roundExponent P sp mb u s).2
    hlen.1 (by rw [hlen.2, hfl])
  refine (pack_enc P sp b2 (by omega) (by omega)).mono ?_
  intro σ _ ⟨hlp, hpn, hpi, hpf⟩ ⟨hbe, hbf, hbs, hbn, hbi, hbfr, hbex⟩
    ⟨hre, hrf, hrs, hrn, hrz, hrinf, hrr⟩
  generalize (roundExponent P sp mb u s).1 = ru at *
  generalize (bias P sp ru _).1 = bu at *
  refine ⟨by rw [hlp]; rfl, ?_, ?_, ?_⟩
  · intro h; exact hpn (by rw [hbn, hrn]; exact h)
  · intro hn hi
    have := hpi (by rw [hbn, hrn]; exact hn) (by rw [hbi]; exact hrinf hi)
    rw [this, hbs, hrs]
  · intro rm hD hnan hinf hE
    obtain ⟨hx, hf, hi⟩ := hrr rm hD
    have hbnan : bu.NaN.eval σ = false := by rw [hbn, hrn]; exact hnan
    have hmsb := toNat_msb σ ru.fraction (by
      apply List.ne_nil_of_length_pos; omega)
    rw [show ru.fraction.length - 1 = sp.f by omega] at hmsb
    unfold finalVal
    by_cases hov : (tlOf sp (toNat σ u.fraction) (toInt σ u.exponent) &&
        overflowToInfCpp rm (u.sign.eval σ)) = true
    · have hbi' : bu.infinity.eval σ = true := by
        rw [hbi, hi]; unfold tlOf at hov; simp only [hov, hinf, Bool.or_true]
      rw [hpi hbnan hbi', hbs, hrs]
      simp [hov]
    · have hov' : (tlOf sp (toNat σ u.fraction) (toInt σ u.exponent) &&
          overflowToInfCpp rm (u.sign.eval σ)) = false := by
        cases h : (tlOf sp (toNat σ u.fraction) (toInt σ u.exponent) &&
          overflowToInfCpp rm (u.sign.eval σ))
        · rfl
        · exact absurd h hov
      have hbi' : bu.infinity.eval σ = false := by
        rw [hbi, hi]; unfold tlOf at hov'; simp only [hov', hinf, Bool.or_false]
      have hx' : toNat σ ru.exponent = finE4 sp (overflowToInfCpp rm (u.sign.eval σ))
          (toNat σ u.fraction) (toInt σ u.exponent) (toNat σ u.exponent % 2 ^ sp.e) := by
        rw [hx]; unfold finE4 tlOf; rfl
      have hf' : toNat σ ru.fraction = finF sp (overflowToInfCpp rm (u.sign.eval σ))
          (toNat σ u.fraction) (toInt σ u.exponent) := by
        rw [hf, hfl]; unfold finF tlOf; rfl
      have hbex' : toNat σ bu.exponent = finE sp (overflowToInfCpp rm (u.sign.eval σ))
          (toNat σ u.fraction) (toInt σ u.exponent) (toNat σ u.exponent % 2 ^ sp.e) := by
        rw [hbex]
        unfold finE
        rw [← hf', ← hx']
        by_cases hh : 2 ^ sp.f ≤ toNat σ ru.fraction
        · rw [ite_pos' hh, ite_pos' (hmsb.mpr hh)]
        · rw [ite_neg' hh, ite_neg' (fun h' => hh (hmsb.mp h'))]
      have hlt : toNat σ bu.exponent < 2 ^ sp.e := by
        have := toNat_lt σ bu.exponent
        rwa [hbe] at this
      have hne := hE (by simpa using hov')
      rw [← hbex'] at hne
      have := hpf hbnan hbi' (by rw [Nat.mod_eq_of_lt hlt]; exact hne)
      rw [this, hbs, hrs]
      have hh : (tlOf sp (toNat σ u.fraction) (toInt σ u.exponent) &&
          overflowToInfCpp rm (u.sign.eval σ)) = false := hov'
      rw [hh]
      simp only [Bool.false_eq_true, ite_false]
      rw [Nat.mod_eq_of_lt hlt, hbfr, hf', hbex']
      simp

/-! ## The whole rounder -/

theorem toNat_mod_int (σ : Asg) (bv : Bv) (e : Nat) (he : e ≤ bv.length) :
    ((toNat σ bv % 2 ^ e : Nat) : Int) = toInt σ bv % ((2 ^ e : Nat) : Int) := by
  rw [Int.natCast_emod, ← toInt_emod σ bv]
  have h : ((2 ^ e : Nat) : Int) ∣ (2 : Int) ^ bv.length := by
    have : ((2 ^ e : Nat) : Int) = (2 : Int) ^ e := by push_cast; rfl
    rw [this]
    exact ⟨2 ^ (bv.length - e), by rw [← Int.pow_add]; congr 1; omega⟩
  rw [Int.emod_emod_of_dvd _ h]

theorem ufVal_fin (σ : Asg) (u : UFloat) (hnan : u.NaN.eval σ = false)
    (hinf : u.infinity.eval σ = false) :
    ufVal σ u = XVal.fin (u.sign.eval σ) (toNat σ u.fraction)
      (toInt σ u.exponent - ((u.fraction.length : Int) - 1)) := by
  unfold ufVal; simp [hnan, hinf]

theorem denormVal_zero (dist : Nat) : denormVal 0 dist = 0 := by
  unfold denormVal; simp

theorem pipe_zero (sp : FSpec) (rm : RM) (neg : Bool) (n2 : Nat) (e1 : Int) (hn : sp.f + 3 ≤ n2) :
    pipeΦ rm neg sp n2 0 e1 = 0 := by
  have h3 : pipeM3 sp 0 e1 = 0 := by
    unfold pipeM3; split <;> simp [denormVal_zero]
  have hP : 0 < 2 ^ sp.f := Nat.two_pow_pos _
  have hm : pipeM rm neg sp n2 0 e1 = 0 := by
    unfold pipeM
    rw [h3]
    simp only [Nat.zero_div, Nat.zero_mod]
    rw [roundUp_zero rm neg 0 _ (by omega)]
    simp
  unfold pipeΦ
  rw [hm]
  have : ¬ (0 = 2 ^ (sp.f + 1)) := by have := Nat.two_pow_pos (sp.f + 1); omega
  rw [ite_neg' this]

theorem pipe_bounds (n pad M : Nat) (hn : 1 ≤ n) (h1 : 2 ^ (n - 1) ≤ M) (h2 : M < 2 ^ n) :
    2 ^ (n + pad - 1) ≤ M * 2 ^ pad ∧ M * 2 ^ pad < 2 ^ (n + pad) := by
  have hp := Nat.two_pow_pos pad
  constructor
  · calc 2 ^ (n + pad - 1) = 2 ^ (n - 1) * 2 ^ pad := by
          rw [← Nat.pow_add]; congr 1; omega
      _ ≤ M * 2 ^ pad := Nat.mul_le_mul_right _ h1
  · rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right h2 hp

theorem roundValCpp_scale (sp : FSpec) (rm : RM) (s : Bool) (M k : Nat) (X : Int) :
    roundValCpp sp rm (XVal.fin s (M * 2 ^ k) (X - k)) = roundValCpp sp rm (XVal.fin s M X) := by
  rw [roundValCpp_fin, roundValCpp_fin, roundMag_scale]

/-- The exponent after the sign extension `rounder` does first. -/
def ex0Of (sp : FSpec) (e : Bv) : Bv :=
  if e.length < max (addressBits sp.f) sp.e + 1 then
    signExt e (max (addressBits sp.f) sp.e + 1) else e

theorem ex0Of_props (sp : FSpec) {n : Nat} (e : Bv) (he : HasBelow.below n e) (he0 : e ≠ []) :
    (ex0Of sp e).length = max e.length (max (addressBits sp.f) sp.e + 1) ∧
    HasBelow.below n (ex0Of sp e) ∧ ex0Of sp e ≠ [] ∧
    ∀ σ, toInt σ (ex0Of sp e) = toInt σ e := by
  have hl : 1 ≤ e.length := by
    cases e with
    | nil => exact absurd rfl he0
    | cons _ _ => simp
  unfold ex0Of
  by_cases h : e.length < max (addressBits sp.f) sp.e + 1
  · rw [ite_pos' h]
    have hlen : (signExt e (max (addressBits sp.f) sp.e + 1)).length =
        max (addressBits sp.f) sp.e + 1 := length_extension _ _ _ (by omega)
    refine ⟨by rw [hlen]; omega, below_extension he _ _, ?_, fun σ => ?_⟩
    · apply List.ne_nil_of_length_pos; rw [hlen]; omega
    · exact toInt_signExt σ e he0 _ (by omega)
  · rw [ite_neg' h]
    exact ⟨by omega, he, he0, fun σ => rfl⟩

/-- The exponent is wide enough for its value: the subtraction in
`normalization_shift` does not overflow. -/
def ExpWide (sp : FSpec) (u : UFloat) (σ : Asg) : Prop :=
  -(2 : Int) ^ (max (addressBits u.fraction.length)
      (max u.exponent.length (max (addressBits sp.f) sp.e + 1) + 1) - 1) ≤
    toInt σ u.exponent - ((u.fraction.length : Int) - 1)

/-- The shift distances of `denormalization_shift` fit into `std::size_t`. -/
def SizeOK (sp : FSpec) (u : UFloat) : Prop :=
  max (addressBits u.fraction.length)
    (max u.exponent.length (max (addressBits sp.f) sp.e + 1) + 1) + 1 ≤ sizeTBits

/-- The record `rounder` builds from the shifted fraction and exponent. -/
def mkU (sg ifl nl : Lit) (fr ex : Bv) : UFloat :=
  { fraction := fr, exponent := ex, sign := sg, NaN := nl, infinity := ifl }

/-- `roundFraction_enc` for the record `rounder` builds. -/
theorem roundFraction_enc2 (sp : FSpec) {s : P.St} {mb : ModeBits} {sg ifl nl : Lit}
    {fr ex : Bv} (hmb : mb.Below (P.next s)) (hsg : sg.Below (P.next s))
    (hinf : ifl.Below (P.next s)) (hnan : nl.Below (P.next s))
    (hfr : HasBelow.below (P.next s) fr) (hex : HasBelow.below (P.next s) ex)
    (hlen : sp.f + 3 ≤ fr.length) (hex0 : ex ≠ []) :
    Encodes P s (roundFraction P sp mb (mkU sg ifl nl fr ex) s) (fun _ => True)
      (fun σ out => out.fraction.length = sp.f + 1 ∧ out.exponent.length = ex.length ∧
        out.sign = sg ∧ out.NaN = nl ∧ out.infinity = ifl ∧
        ∀ rm, mb.Denotes σ rm →
          toNat σ out.fraction =
            (if rfM rm σ sp (mkU sg ifl nl fr ex) = 2 ^ (sp.f + 1) then 2 ^ sp.f else
              rfM rm σ sp (mkU sg ifl nl fr ex)) ∧
          (toInt σ ex + 1 < 2 ^ (ex.length - 1) →
            toInt σ out.exponent = toInt σ ex +
              (if rfM rm σ sp (mkU sg ifl nl fr ex) = 2 ^ (sp.f + 1) ∨
                  (rfM0 σ sp (mkU sg ifl nl fr ex) < 2 ^ sp.f ∧
                    2 ^ sp.f ≤ rfM rm σ sp (mkU sg ifl nl fr ex)) then 1 else 0))) := by
  refine (roundFraction_enc P sp (u := mkU sg ifl nl fr ex) hmb
    ⟨hsg, hinf, show (Lit.const false).Below _ from trivial, hnan, hfr, hex⟩ hlen hex0).mono ?_
  intro σ _ ⟨h1, h2, h3, h4, h5, _, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h7⟩

theorem len_aux (a b c : Nat) : b + 1 ≤ max a (max b c + 1) + 1 - 1 := by
  have h1 := Nat.le_max_right a (max b c + 1)
  have h2 := Nat.le_max_left b c
  omega

/-- The numbers: what the stages of `rounder` leave satisfy the arithmetic of
`pipeline_correct`, so the result is `roundValCpp` of the exact value. -/
theorem rounder_final (sp : FSpec) (mb : ModeBits) (σ : Asg) (u u3 : UFloat)
    (ex0 fr1 ex1 fr2 ex2 : Bv) (δ : Nat) (rm : RM) (R : FVal)
    (hex0 : u.exponent ≠ [])
    (hL0' : ex0.length = max u.exponent.length (max (addressBits sp.f) sp.e + 1))
    (hex0t : ∀ σ : Asg, toInt σ ex0 = toInt σ u.exponent)
    (hn1 : 1 ≤ u.fraction.length)
    (hD : mb.Denotes σ rm) (hnan : u.NaN.eval σ = false) (hinf : u.infinity.eval σ = false)
    (hwide : ExpWide sp u σ)
    (hn_fl : fr1.length = u.fraction.length)
    (hn_el : ex1.length = max (addressBits u.fraction.length) (ex0.length + 1))
    (hn_v : toNat σ fr1 = toNat σ u.fraction * 2 ^ δ)
    (hn_nz : toNat σ u.fraction ≠ 0 →
      2 ^ (u.fraction.length - 1) ≤ toNat σ fr1 ∧
        (-(2 : Int) ^ (max (addressBits u.fraction.length) (ex0.length + 1) - 1) ≤
            toInt σ ex0 - ((u.fraction.length : Int) - 1) →
          toInt σ ex1 = toInt σ ex0 - δ))
    (hd_fl : fr2.length = max fr1.length (sp.f + 3))
    (hd_el : ex2.length = ex1.length + 1)
    (hd_den : toInt σ ex1 < 1 - (sp.bias : Int) →
      toNat σ fr2 = denormVal (toNat σ fr1 * 2 ^ (max fr1.length (sp.f + 3) - fr1.length))
          (1 - (sp.bias : Int) - toInt σ ex1).toNat ∧
        toInt σ ex2 = -(sp.bias : Int))
    (hd_nor : 1 - (sp.bias : Int) ≤ toInt σ ex1 →
      toNat σ fr2 = toNat σ fr1 * 2 ^ (max fr1.length (sp.f + 3) - fr1.length) ∧
        toInt σ ex2 = toInt σ ex1)
    (_hf_len : u3.fraction.length = sp.f + 1) (hf_exlen : u3.exponent.length = ex2.length)
    (hf_sg : u3.sign = u.sign) (hf_nan : u3.NaN = u.NaN) (hf_inf : u3.infinity = u.infinity)
    (hF : ∀ rm : RM, mb.Denotes σ rm →
      (toNat σ u3.fraction =
          if rfM rm σ sp (mkU u.sign u.infinity u.NaN fr2 ex2) = 2 ^ (sp.f + 1) then 2 ^ sp.f
          else rfM rm σ sp (mkU u.sign u.infinity u.NaN fr2 ex2)) ∧
        (toInt σ ex2 + 1 < 2 ^ (ex2.length - 1) →
          toInt σ u3.exponent =
            toInt σ ex2 +
              if rfM rm σ sp (mkU u.sign u.infinity u.NaN fr2 ex2) = 2 ^ (sp.f + 1) ∨
                  (rfM0 σ sp (mkU u.sign u.infinity u.NaN fr2 ex2) < 2 ^ sp.f ∧
                    2 ^ sp.f ≤ rfM rm σ sp (mkU u.sign u.infinity u.NaN fr2 ex2)) then 1
              else 0))
    (hfinT : ∀ rm : RM, mb.Denotes σ rm → u3.NaN.eval σ = false → u3.infinity.eval σ = false →
      ((tlOf sp (toNat σ u3.fraction) (toInt σ u3.exponent) &&
          overflowToInfCpp rm (u3.sign.eval σ)) = false →
        finE sp (overflowToInfCpp rm (u3.sign.eval σ)) (toNat σ u3.fraction)
          (toInt σ u3.exponent) (toNat σ u3.exponent % 2 ^ sp.e) ≠ sp.maxExp) →
      R = finalVal sp (u3.sign.eval σ) (overflowToInfCpp rm (u3.sign.eval σ)) (toNat σ u3.fraction)
        (toInt σ u3.exponent) (toNat σ u3.exponent % 2 ^ sp.e)) :
    R = roundValCpp sp rm (ufVal σ u) := by
  rw [ufVal_fin σ u hnan hinf]
  have hnan3 : u3.NaN.eval σ = false := by rw [hf_nan]; exact hnan
  have hinf3 : u3.infinity.eval σ = false := by rw [hf_inf]; exact hinf
  have hsg3 : u3.sign.eval σ = u.sign.eval σ := by rw [hf_sg]
  obtain ⟨hFfr, hFex⟩ := hF rm hD
  have hbias := sp.bias_pos
  have hL0 := hL0'
  have hn2 : max fr1.length (sp.f + 3) = max u.fraction.length (sp.f + 3) := by rw [hn_fl]
  have hfr2l : fr2.length = max u.fraction.length (sp.f + 3) := by rw [hd_fl, hn2]
  -- the denormalisation, as a function
  have hdd : ∀ F1 e1, F1 = toNat σ fr1 * 2 ^ (max fr1.length (sp.f + 3) - fr1.length) →
      e1 = toInt σ ex1 → toNat σ fr2 = pipeM3 sp F1 e1 ∧ toInt σ ex2 = pipeE2 sp e1 := by
    intro F1 e1 hF1 he1
    subst hF1 he1
    by_cases h : toInt σ ex1 < 1 - (sp.bias : Int)
    · unfold pipeM3 pipeE2; rw [ite_pos' h, ite_pos' h]; exact hd_den h
    · unfold pipeM3 pipeE2; rw [ite_neg' h, ite_neg' h]; exact hd_nor (by omega)
  have hrfM : ∀ F1 e1, toNat σ fr2 = pipeM3 sp F1 e1 →
      rfM rm σ sp (mkU u.sign u.infinity u.NaN fr2 ex2) =
        pipeM rm (u.sign.eval σ) sp (max u.fraction.length (sp.f + 3)) F1 e1 := by
    intro F1 e1 h
    unfold rfM rfM0 rfx mkU pipeM
    simp only [hfr2l, h]
  have hx3 : ∀ e3 : Int, toInt σ u3.exponent = e3 →
      ((toNat σ u3.exponent % 2 ^ sp.e : Nat) : Int) = e3 % ((2 ^ sp.e : Nat) : Int) := by
    intro e3 h
    rw [toNat_mod_int σ u3.exponent sp.e (by
      rw [hf_exlen, hd_el]
      have := sp.he
      have h1 : sp.e < max (addressBits sp.f) sp.e + 1 := by omega
      have h2 : max (addressBits sp.f) sp.e + 1 ≤ ex0.length := by rw [hL0]; omega
      omega), h]
  by_cases hM0 : toNat σ u.fraction = 0
  · have hF1z : toNat σ fr1 * 2 ^ (max fr1.length (sp.f + 3) - fr1.length) = 0 := by
      rw [hn_v, hM0]; simp
    have hdd1 := (hdd _ _ rfl rfl).1
    rw [hF1z] at hdd1
    have hΦ0 : toNat σ u3.fraction = 0 := by
      rw [hFfr, hrfM _ _ hdd1]
      have := pipe_zero sp rm (u.sign.eval σ) (max u.fraction.length (sp.f + 3))
        (toInt σ ex1) (by omega)
      unfold pipeΦ at this; exact this
    have hz := finalVal_zero sp (u.sign.eval σ) (overflowToInfCpp rm (u.sign.eval σ))
      (toInt σ u3.exponent) (toNat σ u3.exponent % 2 ^ sp.e)
    have hfin := hfinT rm hD hnan3 hinf3 (by rw [hΦ0, hsg3]; exact fun _ => hz.1)
    rw [hfin, hΦ0, hsg3, hz.2, hM0, roundValCpp_fin]
    simp [roundMag]
  · obtain ⟨hn_top, hn_ex⟩ := hn_nz hM0
    have hwide' : -(2 : Int) ^ (max (addressBits u.fraction.length) (ex0.length + 1) - 1) ≤
        toInt σ ex0 - ((u.fraction.length : Int) - 1) := by
      rw [hex0t σ, hL0]; exact hwide
    have he1 : toInt σ ex1 = toInt σ u.exponent - δ := by
      rw [← hex0t σ]; exact hn_ex hwide'
    obtain ⟨F1, hF1⟩ : ∃ F1, F1 = toNat σ fr1 * 2 ^ (max fr1.length (sp.f + 3) - fr1.length) :=
      ⟨_, rfl⟩
    obtain ⟨e1, he1'⟩ : ∃ e1, e1 = toInt σ ex1 := ⟨_, rfl⟩
    obtain ⟨n2, hn2'⟩ : ∃ n2, n2 = max u.fraction.length (sp.f + 3) := ⟨_, rfl⟩
    have hdd1 := hdd F1 e1 hF1 he1'
    have hlt1 := toNat_lt σ fr1
    rw [hn_fl] at hlt1
    have hbd := pipe_bounds u.fraction.length (n2 - u.fraction.length) (toNat σ fr1) hn1
      hn_top hlt1
    have hn2n : u.fraction.length + (n2 - u.fraction.length) = n2 := by omega
    rw [hn2n] at hbd
    have hF1' : F1 = toNat σ fr1 * 2 ^ (n2 - u.fraction.length) := by
      rw [hF1, hn_fl, hn2']
    rw [← hF1'] at hbd
    have hrfM' := hrfM F1 e1 hdd1.1
    rw [← hn2'] at hrfM'
    have hΦ : toNat σ u3.fraction = pipeΦ rm (u.sign.eval σ) sp n2 F1 e1 := by
      rw [hFfr, hrfM']; rfl
    have hlt2 : toInt σ ex2 + 1 < 2 ^ (ex2.length - 1) := by
      have hr := toInt_range σ u.exponent hex0
      have hlen1 : 1 ≤ u.exponent.length := by
        cases hh : u.exponent with
        | nil => exact absurd hh hex0
        | cons _ _ => simp
      have hpow : (2 : Int) ^ (u.exponent.length - 1) * 4 ≤ 2 ^ (ex2.length - 1) := by
        have h1 : u.exponent.length + 1 ≤ ex2.length - 1 := by
          rw [hd_el, hn_el, hL0]
          exact len_aux _ _ _
        have h2 : (2 : Nat) ^ (u.exponent.length + 1) ≤ 2 ^ (ex2.length - 1) :=
          Nat.pow_le_pow_right (by decide) h1
        have h3 : (2 : Nat) ^ (u.exponent.length + 1) = 2 ^ (u.exponent.length - 1) * 4 := by
          rw [show u.exponent.length + 1 = (u.exponent.length - 1) + 2 by omega, Nat.pow_add]
        have h4 : (2 : Int) ^ (u.exponent.length - 1) * 4 ≤ 2 ^ (ex2.length - 1) := by
          have := h2; rw [h3] at this; exact_mod_cast this
        exact h4
      have hp0 := two_pow_int_pos (u.exponent.length - 1)
      rw [hdd1.2]
      unfold pipeE2
      split <;> omega
    have hE3 : toInt σ u3.exponent = pipeE3 rm (u.sign.eval σ) sp n2 F1 e1 := by
      rw [hFex hlt2]
      unfold pipeE3
      have hrf0 : rfM0 σ sp (mkU u.sign u.infinity u.NaN fr2 ex2) =
          pipeM3 sp F1 e1 / 2 ^ (n2 - (sp.f + 1)) := by
        unfold rfM0 rfx mkU
        simp only [hfr2l, hdd1.1, hn2']
      rw [hrf0, hrfM', hdd1.2]
    have hpc := pipeline_correct sp rm (u.sign.eval σ) n2 F1 e1 (toNat σ u3.exponent % 2 ^ sp.e)
      (by omega) hbd.1 hbd.2 (by rw [← hE3]; exact hx3 _ rfl)
    rw [← hΦ, ← hE3] at hpc
    have hfin := hfinT rm hD hnan3 hinf3 (by rw [hsg3]; exact hpc.1)
    rw [hfin, hsg3, hpc.2]
    have hF1v : F1 = toNat σ u.fraction * 2 ^ (δ + (n2 - u.fraction.length)) := by
      rw [hF1', hn_v, Nat.pow_add, Nat.mul_assoc]
    have hX : e1 - ((n2 : Int) - 1) = (toInt σ u.exponent - ((u.fraction.length : Int) - 1)) -
        ((δ + (n2 - u.fraction.length) : Nat) : Int) := by
      rw [he1', he1]; omega
    rw [hF1v, hX, roundValCpp_scale]



/-- `round_and_pack`. -/
theorem roundAndPack_enc (sp : FSpec) {s : P.St} {mb : ModeBits} {u : UFloat}
    (hmb : mb.Below (P.next s)) (hu : HasBelow.below (P.next s) u)
    (hfr0 : u.fraction ≠ []) (hex0 : u.exponent ≠ []) (hsz : SizeOK sp u) :
    Encodes P s (roundAndPack P sp mb u s) (fun _ => True)
      (fun σ r => r.length = sp.width ∧
        (u.NaN.eval σ = true → decodeBv sp σ r = FVal.nan) ∧
        (u.NaN.eval σ = false → u.infinity.eval σ = true →
          decodeBv sp σ r = FVal.inf (u.sign.eval σ)) ∧
        ∀ rm, mb.Denotes σ rm → u.NaN.eval σ = false → u.infinity.eval σ = false →
          ExpWide sp u σ → decodeBv sp σ r = roundValCpp sp rm (ufVal σ u)) := by
  unfold roundAndPack rounder
  simp only []
  rw [show (if u.exponent.length < max (addressBits sp.f) sp.e + 1 then
      signExt u.exponent (max (addressBits sp.f) sp.e + 1) else u.exponent) = ex0Of sp u.exponent
    from rfl]
  have hex0p := ex0Of_props sp u.exponent hu.2.2.2.2.2 hex0
  have hNl := normalizationShift_length P u.fraction (ex0Of sp u.exponent) s hfr0
  refine Encodes.bind (normalizationShift_enc P hu.2.2.2.2.1 hex0p.2.1 hfr0 hex0p.2.2.1)
    fun l1 b1 => ?_
  have hn1 : 1 ≤ u.fraction.length := by
    cases hh : u.fraction with
    | nil => exact absurd hh hfr0
    | cons _ _ => simp
  have hpos := addressBits_pos u.fraction.length
  have hDe : sp.e ≤ (normalizationShift P u.fraction (ex0Of sp u.exponent) s).1.2.length := by
    rw [hNl.2, hex0p.1]; omega
  refine Encodes.bind (denormalizationShift_enc P sp b1.1 b1.2 (by
      apply List.ne_nil_of_length_pos; rw [hNl.2]; omega) hDe (by
      rw [hNl.2, hex0p.1]; unfold SizeOK at hsz; omega)) fun l2 b2 => ?_
  have hDl := denormalizationShift_length P sp
    (normalizationShift P u.fraction (ex0Of sp u.exponent) s).1.1
    (normalizationShift P u.fraction (ex0Of sp u.exponent) s).1.2
    (normalizationShift P u.fraction (ex0Of sp u.exponent) s).2
  have hn2 : sp.f + 3 ≤ (denormalizationShift P sp
      (normalizationShift P u.fraction (ex0Of sp u.exponent) s).1.1
      (normalizationShift P u.fraction (ex0Of sp u.exponent) s).1.2
      (normalizationShift P u.fraction (ex0Of sp u.exponent) s).2).1.1.length := by
    rw [hDl.1]; omega
  refine Encodes.bind (roundFraction_enc2 P sp (ModeBits.Below.mono (by omega) hmb) (Lit.Below.mono (by omega) hu.1)
    (Lit.Below.mono (by omega) hu.2.1) (Lit.Below.mono (by omega) hu.2.2.2.1) b2.1 b2.2 hn2
    (by apply List.ne_nil_of_length_pos; rw [hDl.2, hNl.2]; omega)) fun l3 b3 => ?_
  have hRl := roundFraction_length P sp mb
    (mkU u.sign u.infinity u.NaN
      (denormalizationShift P sp (normalizationShift P u.fraction (ex0Of sp u.exponent) s).1.1
        (normalizationShift P u.fraction (ex0Of sp u.exponent) s).1.2
        (normalizationShift P u.fraction (ex0Of sp u.exponent) s).2).1.1
      (denormalizationShift P sp (normalizationShift P u.fraction (ex0Of sp u.exponent) s).1.1
        (normalizationShift P u.fraction (ex0Of sp u.exponent) s).1.2
        (normalizationShift P u.fraction (ex0Of sp u.exponent) s).2).1.2)
    (denormalizationShift P sp (normalizationShift P u.fraction (ex0Of sp u.exponent) s).1.1
        (normalizationShift P u.fraction (ex0Of sp u.exponent) s).1.2
        (normalizationShift P u.fraction (ex0Of sp u.exponent) s).2).2 (by
      show sp.f + 2 ≤ (denormalizationShift P sp _ _ _).1.1.length
      rw [hDl.1]; omega)
  refine (tail_enc P sp (mb := mb) (ModeBits.Below.mono (by omega) hmb) b3 hRl.1 (by
      show sp.e < (roundFraction P sp mb _ _).1.exponent.length
      rw [hRl.2]
      show sp.e < (denormalizationShift P sp _ _ _).1.2.length
      rw [hDl.2, hNl.2, hex0p.1]; omega)).mono ?_
  intro σ _ ⟨hlt, hnanT, hinfT, hfinT⟩ ⟨hf_len, hf_exlen, hf_sg, hf_nan, hf_inf, hF⟩
    ⟨hd_fl, hd_el, hd_den, hd_nor⟩ ⟨hn_fl, hn_el, δ, hn_v, hn_nz⟩
  clear l1 l2 l3 b1 b2 b3 hDe hn2 hRl hDl hNl
  generalize ex0Of sp u.exponent = ex0 at *
  generalize normalizationShift P u.fraction ex0 s = Np at *
  obtain ⟨⟨fr1, ex1⟩, st1⟩ := Np
  simp only [] at *
  generalize denormalizationShift P sp fr1 ex1 st1 = Dp at *
  obtain ⟨⟨fr2, ex2⟩, st2⟩ := Dp
  simp only [] at *
  generalize roundFraction P sp mb (mkU u.sign u.infinity u.NaN fr2 ex2) st2 = rfp at *
  obtain ⟨u3, st3⟩ := rfp
  simp only [] at *
  generalize (pack P sp (bias P sp (roundExponent P sp mb u3 st3).1
    (roundExponent P sp mb u3 st3).2).1 (bias P sp (roundExponent P sp mb u3 st3).1
    (roundExponent P sp mb u3 st3).2).2).1 = rr at *
  refine ⟨hlt, ?_, ?_, ?_⟩
  · intro h; exact hnanT (by rw [hf_nan]; exact h)
  · intro hn hi
    rw [← hf_sg]
    exact hinfT (by rw [hf_nan]; exact hn) (by rw [hf_inf]; exact hi)
  intro rm hD hnan hinf hwide
  exact rounder_final sp mb σ u u3 ex0 fr1 ex1 fr2 ex2 δ rm _ hex0 hex0p.1 hex0p.2.2.2 hn1 hD hnan
    hinf hwide hn_fl hn_el hn_v hn_nz hd_fl hd_el hd_den hd_nor hf_len hf_exlen hf_sg hf_nan
    hf_inf hF (fun rm hD hn3 hi3 hp => hfinT rm hD hn3 hi3 hp)

end Floatbv

namespace Floatbv

open Flattening

variable (P : PropIface)

/-- The exponent width `rounder` works with before `normalization_shift`. -/
def roundExpWidth (sp : FSpec) (u : UFloat) : Nat :=
  max u.exponent.length (max (addressBits sp.f) sp.e + 1)

/-- `ExpWide` holds whenever `n + 2^(l - 1) ≤ 2^w + 1`, for a fraction of
`n` bits, an exponent of `l` bits and the exponent width `w` after
`rounder`'s sign extension: shifting the fraction left by up to `n - 1`
cannot leave the range of the extended exponent. -/
theorem expWide_of_length (sp : FSpec) (u : UFloat) (σ : Asg) (hex0 : u.exponent ≠ [])
    (h : u.fraction.length + 2 ^ (u.exponent.length - 1) ≤ 2 ^ roundExpWidth sp u + 1) :
    ExpWide sp u σ := by
  unfold ExpWide
  unfold roundExpWidth at h
  generalize hL : max u.exponent.length (max (addressBits sp.f) sp.e + 1) = L at *
  have hr := toInt_range σ u.exponent hex0
  have h2 : (2 : Int) ^ L ≤ 2 ^ (max (addressBits u.fraction.length) (L + 1) - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide)
      (by have := Nat.le_max_right (addressBits u.fraction.length) (L + 1); omega)
  have h4 : ((u.fraction.length : Nat) : Int) + 2 ^ (u.exponent.length - 1) ≤ 2 ^ L + 1 := by
    exact_mod_cast h
  omega

/-- `round_and_pack` rounds correctly: for every format and rounding mode,
in every model of the constraints it adds, the result decodes to
`roundValCpp` of the exact value of a finite input; NaN gives NaN and an
infinity the infinity of its sign. -/
theorem roundAndPack_correct (sp : FSpec) {s : P.St} {mb : ModeBits} {u : UFloat}
    (hmb : mb.Below (P.next s)) (hu : HasBelow.below (P.next s) u)
    (hfr0 : u.fraction ≠ []) (hex0 : u.exponent ≠ [])
    (hwide : u.fraction.length + 2 ^ (u.exponent.length - 1) ≤ 2 ^ roundExpWidth sp u + 1)
    (hsz : roundExpWidth sp u + 2 ≤ sizeTBits ∧ addressBits u.fraction.length + 1 ≤ sizeTBits)
    (σ : Asg) (hσ : P.sat (roundAndPack P sp mb u s).2 σ) :
    (roundAndPack P sp mb u s).1.length = sp.width ∧
    (u.NaN.eval σ = true → decodeBv sp σ (roundAndPack P sp mb u s).1 = FVal.nan) ∧
    (u.NaN.eval σ = false → u.infinity.eval σ = true →
      decodeBv sp σ (roundAndPack P sp mb u s).1 = FVal.inf (u.sign.eval σ)) ∧
    ∀ rm, mb.Denotes σ rm → u.NaN.eval σ = false → u.infinity.eval σ = false →
      decodeBv sp σ (roundAndPack P sp mb u s).1 = roundValCpp sp rm (ufVal σ u) := by
  have hsz' : SizeOK sp u := by
    unfold SizeOK; unfold roundExpWidth at hsz
    generalize max u.exponent.length (max (addressBits sp.f) sp.e + 1) = L at *
    have : max (addressBits u.fraction.length) (L + 1) ≤ sizeTBits - 1 :=
      Nat.max_le.mpr ⟨by omega, by omega⟩
    omega
  obtain ⟨_, _, hR⟩ := (roundAndPack_enc P sp hmb hu hfr0 hex0 hsz').sound σ hσ
  obtain ⟨h1, h2, h3, h4⟩ := hR
  exact ⟨h1, h2, h3, fun rm hD hn hi => h4 rm hD hn hi (expWide_of_length sp u σ hex0 hwide)⟩

end Floatbv
