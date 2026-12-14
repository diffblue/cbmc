/-
Module: From the rounded significand to the packed result

The last three stages of `round_and_pack` (`round_exponent`, `bias`, `pack`)
as a function of the rounded fraction `φ` (`f + 1` bits) and its exponent
`e3`: `finalVal`.  `finalVal_normal`, `finalVal_subnormal` and
`finalVal_zero` say that, for the fraction and exponent `round_fraction`
leaves, it is what `roundValWith` makes of the rounded magnitude.  No
circuits here.
-/

import Floatbv.Proof.Pack

namespace Floatbv

open Flattening

/-! ## Facts about a format -/

theorem FSpec.two_pow_e (sp : FSpec) : 2 ^ sp.e = 2 * sp.bias + 2 := by
  unfold FSpec.bias
  have h : 2 ^ sp.e = 2 * 2 ^ (sp.e - 1) := by
    rw [← Nat.pow_succ']; congr 1; have := sp.he; omega
  have h1 : 1 ≤ 2 ^ (sp.e - 1) := Nat.two_pow_pos _
  omega

theorem FSpec.maxExp_nat (sp : FSpec) : sp.maxExp = 2 * sp.bias + 1 := by
  unfold FSpec.maxExp; have := sp.two_pow_e; omega

theorem FSpec.maxN_eq (sp : FSpec) :
    sp.maxN = (2 ^ (sp.f + 1) - 1) * 2 ^ (2 * sp.bias - 1) := by
  have hb := sp.bias_pos
  unfold FSpec.maxN scaledMag
  rw [sp.maxExp_nat, ite_neg' (show ¬ (2 * sp.bias + 1 - 1 = 0) by omega)]
  have h1 : 1 ≤ 2 ^ sp.f := Nat.two_pow_pos _
  have h2 : 2 ^ (sp.f + 1) = 2 * 2 ^ sp.f := by rw [Nat.pow_succ]; omega
  rw [show 2 ^ sp.f + (2 ^ sp.f - 1) = 2 ^ (sp.f + 1) - 1 by omega,
    show 2 * sp.bias + 1 - 1 - 1 = 2 * sp.bias - 1 by omega]

/-! ## `round_exponent`, `bias`, `pack` -/

/-- `exponent_too_large`: the exponent is at least `bias + 1` and the
fraction is not zero. -/
def tlOf (sp : FSpec) (φ : Nat) (e3 : Int) : Bool :=
  decide ((sp.bias : Int) + 1 ≤ e3) && decide (φ ≠ 0)

/-- The fraction `round_exponent` leaves, as a number. -/
def finF (sp : FSpec) (ovf : Bool) (φ : Nat) (e3 : Int) : Nat :=
  if tlOf sp φ e3 && !ovf then 2 ^ (sp.f + 1) - 1 else φ

/-- The exponent `round_exponent` leaves (`x3` is the low `e` bits of the
exponent `e3`, as a number). -/
def finE4 (sp : FSpec) (ovf : Bool) (φ : Nat) (e3 : Int) (x3 : Nat) : Nat :=
  if tlOf sp φ e3 && !ovf then sp.bias else x3

/-- The exponent field `bias` leaves. -/
def finE (sp : FSpec) (ovf : Bool) (φ : Nat) (e3 : Int) (x3 : Nat) : Nat :=
  if 2 ^ sp.f ≤ finF sp ovf φ e3 then (finE4 sp ovf φ e3 x3 + sp.bias) % 2 ^ sp.e else 0

/-- What the last three stages produce, as `decode` reads it (the infinity
flag is `tl && ovf`). -/
def finalVal (sp : FSpec) (neg ovf : Bool) (φ : Nat) (e3 : Int) (x3 : Nat) : FVal :=
  if tlOf sp φ e3 && ovf then FVal.inf neg
  else FVal.fin neg (scaledMag sp.f (finE sp ovf φ e3 x3) (finF sp ovf φ e3 % 2 ^ sp.f))

theorem scaledMag_zero (f F : Nat) : scaledMag f 0 F = F := by simp [scaledMag]

theorem scaledMag_pos (f E F : Nat) (h : E ≠ 0) :
    scaledMag f E F = (2 ^ f + F) * 2 ^ (E - 1) := by
  unfold scaledMag; rw [ite_neg' h]

/-- Adding the bias to the low bits of an exponent. -/
theorem bias_mod (sp : FSpec) (e3 : Int) (x3 : Nat) (hx3 : (x3 : Int) = e3 % ((2 ^ sp.e : Nat) : Int))
    (h1 : 1 - (sp.bias : Int) ≤ e3) (h2 : e3 ≤ sp.bias) :
    (x3 + sp.bias) % 2 ^ sp.e = (e3 + sp.bias).toNat := by
  have hM := sp.two_pow_e
  have hb := sp.bias_pos
  have h3 : (((x3 + sp.bias) % 2 ^ sp.e : Nat) : Int) = (e3 + sp.bias) := by
    rw [Int.natCast_emod, Int.natCast_add, hx3, Int.emod_add_emod]
    apply Int.emod_eq_of_lt (by omega)
    omega
  omega

theorem finalVal_normal (sp : FSpec) (neg ovf : Bool) (φ : Nat) (e3 : Int) (x3 : Nat)
    (hx3 : (x3 : Int) = e3 % ((2 ^ sp.e : Nat) : Int))
    (h1 : 2 ^ sp.f ≤ φ) (h2 : φ < 2 ^ (sp.f + 1)) (h3 : 1 - (sp.bias : Int) ≤ e3) :
    ((tlOf sp φ e3 && ovf) = false → finE sp ovf φ e3 x3 ≠ sp.maxExp) ∧
    finalVal sp neg ovf φ e3 x3 =
      (if φ * 2 ^ (e3 + sp.bias - 1).toNat ≤ sp.maxN then
        FVal.fin neg (φ * 2 ^ (e3 + sp.bias - 1).toNat)
      else if ovf then FVal.inf neg else FVal.fin neg sp.maxN) := by
  have hb := sp.bias_pos
  have hP : 0 < 2 ^ sp.f := Nat.two_pow_pos _
  have hP2 : 2 ^ (sp.f + 1) = 2 * 2 ^ sp.f := by rw [Nat.pow_succ]; omega
  have hmaxN := sp.maxN_eq
  have hme := sp.maxExp_nat
  have hne : φ ≠ 0 := by omega
  by_cases hl : e3 ≤ sp.bias
  · have htl : tlOf sp φ e3 = false := by
      unfold tlOf; simp; omega
    have hE : finE sp ovf φ e3 x3 = (e3 + sp.bias).toNat := by
      unfold finE finF finE4
      rw [htl]
      simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      rw [ite_pos' h1]
      exact bias_mod sp e3 x3 hx3 h3 hl
    have hF : finF sp ovf φ e3 = φ := by unfold finF; rw [htl]; simp
    have hN : φ * 2 ^ (e3 + sp.bias - 1).toNat ≤ sp.maxN := by
      rw [hmaxN]
      apply Nat.mul_le_mul (by omega)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨fun _ => ?_, ?_⟩
    · rw [hE, hme]; omega
    · unfold finalVal
      rw [htl, hE, hF, ite_pos' hN]
      simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      rw [scaledMag_pos _ _ _ (by omega)]
      have : φ % 2 ^ sp.f = φ - 2 ^ sp.f := by
        rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
      rw [this, show 2 ^ sp.f + (φ - 2 ^ sp.f) = φ by omega,
        show (e3 + sp.bias).toNat - 1 = (e3 + sp.bias - 1).toNat by omega]
  · have htl : tlOf sp φ e3 = true := by
      unfold tlOf; simp; omega
    have hN : ¬ φ * 2 ^ (e3 + sp.bias - 1).toNat ≤ sp.maxN := by
      rw [hmaxN]
      intro hle
      have h4 : 2 ^ sp.f * 2 ^ (2 * sp.bias) ≤ φ * 2 ^ (e3 + sp.bias - 1).toNat :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by decide) (by omega))
      have h5 : 2 ^ sp.f * 2 ^ (2 * sp.bias) = 2 ^ (sp.f + 1) * 2 ^ (2 * sp.bias - 1) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have h6 : (2 ^ (sp.f + 1) - 1) * 2 ^ (2 * sp.bias - 1) <
          2 ^ (sp.f + 1) * 2 ^ (2 * sp.bias - 1) := by
        apply Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      omega
    rw [ite_neg' hN]
    cases ovf with
    | true =>
      refine ⟨fun h => ?_, ?_⟩
      · rw [htl] at h; simp at h
      · unfold finalVal; rw [htl]; simp
    | false =>
      have hF : finF sp false φ e3 = 2 ^ (sp.f + 1) - 1 := by unfold finF; rw [htl]; simp
      have hE4 : finE4 sp false φ e3 x3 = sp.bias := by unfold finE4; rw [htl]; simp
      have hE : finE sp false φ e3 x3 = 2 * sp.bias := by
        unfold finE; rw [hF, hE4, ite_pos' (by omega)]
        have := sp.two_pow_e
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      refine ⟨fun _ => ?_, ?_⟩
      · rw [hE, hme]; omega
      · unfold finalVal; rw [htl, hE, hF]
        simp only [Bool.true_and, Bool.false_eq_true, ite_false]
        rw [scaledMag_pos _ _ _ (by omega)]
        have : (2 ^ (sp.f + 1) - 1) % 2 ^ sp.f = 2 ^ sp.f - 1 := by
          rw [hP2, Nat.mod_eq_sub_mod (a := 2 * 2 ^ sp.f - 1) (b := 2 ^ sp.f) (by omega),
            Nat.mod_eq_of_lt (by omega)]
          omega
        rw [this, hmaxN, show 2 ^ sp.f + (2 ^ sp.f - 1) = 2 ^ (sp.f + 1) - 1 by omega]

theorem finalVal_zero (sp : FSpec) (neg ovf : Bool) (e3 : Int) (x3 : Nat) :
    finE sp ovf 0 e3 x3 ≠ sp.maxExp ∧ finalVal sp neg ovf 0 e3 x3 = FVal.fin neg 0 := by
  have htl : tlOf sp 0 e3 = false := by unfold tlOf; simp
  have hP : 0 < 2 ^ sp.f := Nat.two_pow_pos _
  have hE : finE sp ovf 0 e3 x3 = 0 := by
    unfold finE finF; rw [htl]; simp
  have hme := sp.maxExp_nat
  have hb := sp.bias_pos
  refine ⟨by omega, ?_⟩
  unfold finalVal
  rw [htl, hE]
  simp [finF, htl, scaledMag_zero]

theorem finalVal_subnormal (sp : FSpec) (neg ovf : Bool) (φ : Nat) (e3 : Int) (x3 : Nat)
    (hx3 : (x3 : Int) = e3 % ((2 ^ sp.e : Nat) : Int))
    (h : (φ < 2 ^ sp.f ∧ e3 = -(sp.bias : Int)) ∨ (φ = 2 ^ sp.f ∧ e3 = 1 - (sp.bias : Int))) :
    ((tlOf sp φ e3 && ovf) = false → finE sp ovf φ e3 x3 ≠ sp.maxExp) ∧
    finalVal sp neg ovf φ e3 x3 = FVal.fin neg φ := by
  have hb := sp.bias_pos
  have hP : 0 < 2 ^ sp.f := Nat.two_pow_pos _
  have hme := sp.maxExp_nat
  have htl : tlOf sp φ e3 = false := by
    unfold tlOf; rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> simp <;> omega
  have hF : finF sp ovf φ e3 = φ := by unfold finF; rw [htl]; simp
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hE : finE sp ovf φ e3 x3 = 0 := by
      unfold finE; rw [hF, ite_neg' (by omega)]
    refine ⟨fun _ => by omega, ?_⟩
    unfold finalVal; rw [htl, hE, hF]
    simp [scaledMag_zero, Nat.mod_eq_of_lt h1]
  · have hE : finE sp ovf φ e3 x3 = 1 := by
      unfold finE; rw [hF, ite_pos' (by omega)]
      unfold finE4; rw [htl]
      simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      rw [bias_mod sp e3 x3 hx3 (by omega) (by omega)]; omega
    refine ⟨fun _ => by omega, ?_⟩
    unfold finalVal; rw [htl, hE, hF]
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    rw [scaledMag_pos _ _ _ (by omega), h1]
    simp

/-! ## The whole pipeline, on numbers -/

theorem roundValCpp_fin (sp : FSpec) (rm : RM) (s : Bool) (M : Nat) (X : Int) :
    roundValCpp sp rm (XVal.fin s M X) =
      if roundMag sp rm s M X ≤ sp.maxN then FVal.fin s (roundMag sp rm s M X)
      else if overflowToInfCpp rm s then FVal.inf s else FVal.fin s sp.maxN := rfl

theorem denormVal_lt (F dist n : Nat) (hn : 2 ≤ n) (hF : F < 2 ^ n) (hd : 1 ≤ dist) :
    denormVal F dist < 2 ^ (n - 1) := by
  have hK : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by rw [← Nat.pow_succ']; congr 1; omega
  have hFn : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hQ : F / 2 ^ dist ≤ F / 2 := by
    apply Nat.div_le_div_left _ (by decide)
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ dist := Nat.pow_le_pow_right (by decide) hd
  have hQ2 : F / 2 < 2 ^ (n - 1) := by omega
  rw [denormVal_eq]
  generalize F / 2 ^ dist = Q at *
  split <;> omega

/-- The rounded significand and exponent of the stages from
`denormalization_shift` on, for a normalised significand `F1` of `n2` bits
with exponent `e1`. -/
def pipeM3 (sp : FSpec) (F1 : Nat) (e1 : Int) : Nat :=
  if e1 < 1 - (sp.bias : Int) then denormVal F1 (1 - (sp.bias : Int) - e1).toNat else F1

def pipeE2 (sp : FSpec) (e1 : Int) : Int :=
  if e1 < 1 - (sp.bias : Int) then -(sp.bias : Int) else e1

def pipeM (rm : RM) (neg : Bool) (sp : FSpec) (n2 : Nat) (F1 : Nat) (e1 : Int) : Nat :=
  pipeM3 sp F1 e1 / 2 ^ (n2 - (sp.f + 1)) +
    (roundUp rm neg (pipeM3 sp F1 e1 / 2 ^ (n2 - (sp.f + 1)))
      (pipeM3 sp F1 e1 % 2 ^ (n2 - (sp.f + 1))) (n2 - (sp.f + 1))).toNat

def pipeΦ (rm : RM) (neg : Bool) (sp : FSpec) (n2 : Nat) (F1 : Nat) (e1 : Int) : Nat :=
  if pipeM rm neg sp n2 F1 e1 = 2 ^ (sp.f + 1) then 2 ^ sp.f else pipeM rm neg sp n2 F1 e1

def pipeE3 (rm : RM) (neg : Bool) (sp : FSpec) (n2 : Nat) (F1 : Nat) (e1 : Int) : Int :=
  pipeE2 sp e1 + (if pipeM rm neg sp n2 F1 e1 = 2 ^ (sp.f + 1) ∨
      (pipeM3 sp F1 e1 / 2 ^ (n2 - (sp.f + 1)) < 2 ^ sp.f ∧
        2 ^ sp.f ≤ pipeM rm neg sp n2 F1 e1) then 1 else 0)

theorem pipeline_correct (sp : FSpec) (rm : RM) (neg : Bool) (n2 F1 : Nat) (e1 : Int) (x3 : Nat)
    (hn : sp.f + 3 ≤ n2) (h1 : 2 ^ (n2 - 1) ≤ F1) (h2 : F1 < 2 ^ n2)
    (hx3 : (x3 : Int) = pipeE3 rm neg sp n2 F1 e1 % ((2 ^ sp.e : Nat) : Int)) :
    ((tlOf sp (pipeΦ rm neg sp n2 F1 e1) (pipeE3 rm neg sp n2 F1 e1) &&
        overflowToInfCpp rm neg) = false →
      finE sp (overflowToInfCpp rm neg) (pipeΦ rm neg sp n2 F1 e1) (pipeE3 rm neg sp n2 F1 e1) x3 ≠
        sp.maxExp) ∧
    finalVal sp neg (overflowToInfCpp rm neg) (pipeΦ rm neg sp n2 F1 e1)
        (pipeE3 rm neg sp n2 F1 e1) x3 =
      roundValCpp sp rm (XVal.fin neg F1 (e1 - ((n2 : Int) - 1))) := by
  have hb := sp.bias_pos
  have hP : 0 < 2 ^ sp.f := Nat.two_pow_pos _
  have hP2 : 2 ^ (sp.f + 1) = 2 * 2 ^ sp.f := by rw [Nat.pow_succ]; omega
  obtain ⟨x, hx⟩ : ∃ x, x = n2 - (sp.f + 1) := ⟨_, rfl⟩
  have hx2 : 2 ≤ x := by omega
  have hA : 2 ^ (n2 - 1) = 2 ^ sp.f * 2 ^ x := by rw [← Nat.pow_add]; congr 1; omega
  have hB : 2 ^ n2 = 2 ^ (sp.f + 1) * 2 ^ x := by rw [← Nat.pow_add]; congr 1; omega
  have hxp : 0 < 2 ^ x := Nat.two_pow_pos _
  rw [roundValCpp_fin]
  by_cases hs : e1 < 1 - (sp.bias : Int)
  · obtain ⟨dist, hdd⟩ : ∃ dist, dist = (1 - (sp.bias : Int) - e1).toNat := ⟨_, rfl⟩
    have hd1 : 1 ≤ dist := by omega
    have hdist : (dist : Int) = 1 - (sp.bias : Int) - e1 := by omega
    have hrm := roundMag_subnormal sp rm neg n2 F1 dist hn h1 h2 hd1
    rw [← hx] at hrm
    have hX : (1 - (sp.bias : Int) - (dist : Int)) - ((n2 : Int) - 1) = e1 - ((n2 : Int) - 1) := by
      omega
    rw [hX] at hrm
    have hM3 : pipeM3 sp F1 e1 = denormVal F1 dist := by unfold pipeM3; rw [ite_pos' hs, hdd]
    have hE2 : pipeE2 sp e1 = -(sp.bias : Int) := by unfold pipeE2; rw [ite_pos' hs]
    have hm : pipeM rm neg sp n2 F1 e1 = denormVal F1 dist / 2 ^ x +
        (roundUp rm neg (denormVal F1 dist / 2 ^ x) (denormVal F1 dist % 2 ^ x) x).toNat := by
      unfold pipeM; rw [hM3, ← hx]
    have hlt := denormVal_lt F1 dist n2 (by omega) h2 hd1
    have hm0 : denormVal F1 dist / 2 ^ x < 2 ^ sp.f :=
      (Nat.div_lt_iff_lt_mul hxp).mpr (by rw [← hA]; exact hlt)
    have hile := Bool.toNat_le_one (roundUp rm neg (denormVal F1 dist / 2 ^ x)
      (denormVal F1 dist % 2 ^ x) x)
    have hmax : 2 ^ sp.f ≤ sp.maxN := by
      rw [sp.maxN_eq]
      have h3 : 2 ^ sp.f ≤ 2 ^ (sp.f + 1) - 1 := by omega
      calc 2 ^ sp.f ≤ 2 ^ (sp.f + 1) - 1 := h3
        _ = (2 ^ (sp.f + 1) - 1) * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.two_pow_pos _)
    obtain ⟨e3', hΦ, hE3, hsub⟩ : ∃ e3', pipeΦ rm neg sp n2 F1 e1 = pipeM rm neg sp n2 F1 e1 ∧
        pipeE3 rm neg sp n2 F1 e1 = e3' ∧
        ((pipeM rm neg sp n2 F1 e1 < 2 ^ sp.f ∧ e3' = -(sp.bias : Int)) ∨
          (pipeM rm neg sp n2 F1 e1 = 2 ^ sp.f ∧ e3' = 1 - (sp.bias : Int))) := by
      have hw : ¬ pipeM rm neg sp n2 F1 e1 = 2 ^ (sp.f + 1) := by omega
      have hΦ : pipeΦ rm neg sp n2 F1 e1 = pipeM rm neg sp n2 F1 e1 := by
        unfold pipeΦ; rw [ite_neg' hw]
      by_cases hl : pipeM rm neg sp n2 F1 e1 < 2 ^ sp.f
      · refine ⟨-(sp.bias : Int), hΦ, ?_, Or.inl ⟨hl, rfl⟩⟩
        unfold pipeE3; rw [hE2, hM3, ← hx, ite_neg' (by rintro (h | ⟨_, h⟩) <;> omega)]; simp
      · refine ⟨1 - (sp.bias : Int), hΦ, ?_, Or.inr ⟨by omega, rfl⟩⟩
        unfold pipeE3; rw [hE2, hM3, ← hx, ite_pos' (Or.inr ⟨hm0, by omega⟩)]; omega
    have hfv := finalVal_subnormal sp neg (overflowToInfCpp rm neg) (pipeM rm neg sp n2 F1 e1) e3' x3
      (by rw [hx3, hE3]) hsub
    rw [hΦ, hE3]
    rw [← hm] at hrm
    rw [hrm, ite_pos' (by omega)]
    exact hfv
  · have hrm := roundMag_normal sp rm neg n2 F1 e1 hn h1 h2 (by omega)
    rw [← hx] at hrm
    have hM3 : pipeM3 sp F1 e1 = F1 := by unfold pipeM3; rw [ite_neg' hs]
    have hE2 : pipeE2 sp e1 = e1 := by unfold pipeE2; rw [ite_neg' hs]
    have hm : pipeM rm neg sp n2 F1 e1 = F1 / 2 ^ x + (roundUp rm neg (F1 / 2 ^ x) (F1 % 2 ^ x) x).toNat := by
      unfold pipeM; rw [hM3, ← hx]
    have hm0lo : 2 ^ sp.f ≤ F1 / 2 ^ x := (Nat.le_div_iff_mul_le hxp).mpr (by rw [← hA]; exact h1)
    have hm0hi : F1 / 2 ^ x < 2 ^ (sp.f + 1) := (Nat.div_lt_iff_lt_mul hxp).mpr (by rw [← hB]; exact h2)
    have hile := Bool.toNat_le_one (roundUp rm neg (F1 / 2 ^ x) (F1 % 2 ^ x) x)
    have hcond : ¬ (F1 / 2 ^ x < 2 ^ sp.f) := by omega
    obtain ⟨φ', e3', hΦ, hE3, hN, hφ1, hφ2, he3⟩ : ∃ φ' e3', pipeΦ rm neg sp n2 F1 e1 = φ' ∧
        pipeE3 rm neg sp n2 F1 e1 = e3' ∧
        φ' * 2 ^ (e3' + sp.bias - 1).toNat = pipeM rm neg sp n2 F1 e1 * 2 ^ (e1 + sp.bias - 1).toNat ∧
        2 ^ sp.f ≤ φ' ∧ φ' < 2 ^ (sp.f + 1) ∧ 1 - (sp.bias : Int) ≤ e3' := by
      by_cases hw : pipeM rm neg sp n2 F1 e1 = 2 ^ (sp.f + 1)
      · refine ⟨2 ^ sp.f, e1 + 1, ?_, ?_, ?_, Nat.le_refl _, by omega, by omega⟩
        · unfold pipeΦ; rw [ite_pos' hw]
        · unfold pipeE3; rw [hE2, ite_pos' (Or.inl hw)]
        · rw [hw, hP2, show (e1 + 1 + sp.bias - 1).toNat = (e1 + sp.bias - 1).toNat + 1 by omega,
            Nat.pow_succ]
          ac_rfl
      · refine ⟨pipeM rm neg sp n2 F1 e1, e1, ?_, ?_, rfl, by omega, by omega, by omega⟩
        · unfold pipeΦ; rw [ite_neg' hw]
        · unfold pipeE3; rw [hE2, hM3, ← hx, ite_neg' (by rintro (h | ⟨h, _⟩) <;> omega)]; simp
    have hfv := finalVal_normal sp neg (overflowToInfCpp rm neg) φ' e3' x3
      (by rw [hx3, hE3]) hφ1 hφ2 he3
    rw [hΦ, hE3] at *
    rw [hN] at hfv
    rw [← hm] at hrm
    rw [hrm]
    exact hfv

end Floatbv
