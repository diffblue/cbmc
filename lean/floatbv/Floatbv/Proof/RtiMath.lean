/-
Module: The arithmetic of `round_to_integral`

Rounding a pattern to a multiple of `2^D` (the `unit` of the code) is
rounding the scaled magnitude to a multiple of `2^fracBits`, with the same
decision, and the pattern of the result decodes to the value `roundIntegral`
(`Spec/Integral.lean`) says.
-/

import Floatbv.Proof.Relation
import Floatbv.Proof.ToIntegerMath
import Floatbv.Spec.Integral

namespace Floatbv

open Flattening

theorem div_mod_pat (f E Y : Nat) (hY : Y < 2 ^ f) :
    (E * 2 ^ f + Y) / 2 ^ f = E ∧ (E * 2 ^ f + Y) % 2 ^ f = Y := by
  have hp := two_pow_pos f
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hY]; omega
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hY]

/-- The pattern `(E-1) * 2^f + X`, for a significand `X` in `[2^f, 2^(f+1)]`,
has the scaled magnitude `X * 2^(E-1)`. -/
theorem pattern_scaled (f E X : Nat) (hE : 1 ≤ E) (h1 : 2 ^ f ≤ X) (h2 : X ≤ 2 ^ (f + 1)) :
    scaledMag f (((E - 1) * 2 ^ f + X) / 2 ^ f) (((E - 1) * 2 ^ f + X) % 2 ^ f) =
      X * 2 ^ (E - 1) := by
  have hp := two_pow_pos f
  have hp2 : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ]; omega
  by_cases hY : X < 2 ^ (f + 1)
  · have e : (E - 1) * 2 ^ f + X = E * 2 ^ f + (X - 2 ^ f) := by
      have : E * 2 ^ f = (E - 1) * 2 ^ f + 2 ^ f := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    obtain ⟨h3, h4⟩ := div_mod_pat f E (X - 2 ^ f) (by omega)
    rw [e, h3, h4]
    unfold scaledMag
    rw [ite_neg' (by omega)]
    congr 1; omega
  · have hX : X = 2 ^ (f + 1) := by omega
    have e : (E - 1) * 2 ^ f + X = (E + 1) * 2 ^ f + 0 := by
      have : (E + 1) * 2 ^ f = (E - 1) * 2 ^ f + 2 * 2 ^ f := by
        have : E + 1 = (E - 1) + 2 := by omega
        rw [this, Nat.add_mul]
      omega
    obtain ⟨h3, h4⟩ := div_mod_pat f (E + 1) 0 (by omega)
    rw [e, h3, h4]
    unfold scaledMag
    rw [ite_neg' (by omega), hX]
    rw [Nat.add_zero, Nat.mul_comm (2 ^ (f + 1)), ← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega

theorem maxN_eq (sp : FSpec) : sp.maxN = scaledMag sp.f (sp.maxExp - 1) (2 ^ sp.f - 1) := rfl

theorem scaledMag_le_maxN (sp : FSpec) (E F : Nat) (hF : F < 2 ^ sp.f) (hE : E < sp.maxExp) :
    scaledMag sp.f E F ≤ sp.maxN := by
  have hm := maxExp_pos sp
  have hp := two_pow_pos sp.f
  rw [maxN_eq]
  by_cases h : F + 2 ^ sp.f * E = (2 ^ sp.f - 1) + 2 ^ sp.f * (sp.maxExp - 1)
  · obtain ⟨rfl, rfl⟩ := key_inj hF (by omega) h
    exact Nat.le_refl _
  · have : F + 2 ^ sp.f * E < (2 ^ sp.f - 1) + 2 ^ sp.f * (sp.maxExp - 1) := by
      have h1 : 2 ^ sp.f * E ≤ 2 ^ sp.f * (sp.maxExp - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    exact Nat.le_of_lt ((scaledMag_lt_iff hF (by omega)).mp this)

theorem maxN_lt_inf (sp : FSpec) : sp.maxN < scaledMag sp.f sp.maxExp 0 := by
  have hm := maxExp_pos sp
  have hp := two_pow_pos sp.f
  rw [maxN_eq, ← scaledMag_lt_iff (by omega) hp]
  have : 2 ^ sp.f * sp.maxExp = 2 ^ sp.f * (sp.maxExp - 1) + 2 ^ sp.f := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

/-- What a pattern with exponent `E` and fraction `F` denotes, as the
`roundIntegral` of the rounded magnitude does: finite if the magnitude is
representable, else infinity. -/
theorem decode_pat (sp : FSpec) (bs : List Bool) (E F : Nat) (s : Bool)
    (hE : expField sp bs = E) (hF : fracField sp bs = F) (hs : signField bs = s)
    (hFl : F < 2 ^ sp.f) (hEl : E ≤ sp.maxExp) (hinf : E = sp.maxExp → F = 0) :
    decode sp bs = if scaledMag sp.f E F ≤ sp.maxN then .fin s (scaledMag sp.f E F) else .inf s := by
  unfold decode
  rw [hE, hF, hs]
  dsimp only
  by_cases h : E = sp.maxExp
  · have h0 := hinf h
    subst h0
    rw [ite_pos' h, ite_pos' rfl, ite_neg']
    rw [h]; exact Nat.not_le.mpr (maxN_lt_inf sp)
  · rw [ite_neg' h, ite_pos' (scaledMag_le_maxN sp E F hFl (by omega))]

/-! ## The rounding decision -/

/-- The decision `round_up` computes, as a function of the mode and the
three bits. -/
def roundUpC (rm : RM) (sign lsb rbit sticky : Bool) : Bool :=
  match rm with
  | .even => rbit && (lsb || sticky)
  | .away => rbit
  | .plusInf => !sign && (rbit || sticky)
  | .minusInf => sign && (rbit || sticky)
  | .zero => false

/-- The three bits determine the decision. -/
theorem roundUpC_eq (rm : RM) (neg : Bool) (m0 r d : Nat) (hd : 1 ≤ d) (hr : r < 2 ^ d)
    (lsb rbit sticky : Bool) (hl : lsb = decide (m0 % 2 = 1))
    (hrb : rbit = decide (2 ^ (d - 1) ≤ r)) (hs : sticky = decide (r % 2 ^ (d - 1) ≠ 0)) :
    roundUpC rm neg lsb rbit sticky = roundUp rm neg m0 r d := by
  have hH : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hpos := two_pow_pos (d - 1)
  subst hl hrb hs
  simp only [roundUp, roundUpC]
  generalize 2 ^ (d - 1) = H at *
  by_cases h1 : r < H
  · have hm : r % H = r := Nat.mod_eq_of_lt h1
    by_cases h2 : m0 % 2 = 1 <;> cases rm <;> cases neg <;>
      simp [hm, h2]
    all_goals (apply Bool.eq_iff_iff.mpr
               simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
                 decide_eq_false_iff_not, beq_iff_eq]
               omega)
  · have hm : r % H = r - H := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases h2 : m0 % 2 = 1 <;> cases rm <;> cases neg <;>
      simp [hm, h2]
    all_goals (apply Bool.eq_iff_iff.mpr
               simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
                 decide_eq_false_iff_not, beq_iff_eq]
               omega)

theorem roundUp_scale_u (rm : RM) (neg : Bool) (m0 ρ D k : Nat) (hD : 1 ≤ D) :
    roundUp rm neg m0 (ρ * 2 ^ k) (D + k) = roundUp rm neg m0 ρ D := by
  have hk := two_pow_pos k
  have h : 2 ^ (D + k - 1) = 2 ^ (D - 1) * 2 ^ k := by
    rw [← Nat.pow_add]; congr 1; omega
  have hlt : ∀ a b : Nat, (a * 2 ^ k < b * 2 ^ k) = (a < b) := fun a b => by
    exact propext (Nat.mul_lt_mul_right hk)
  have hle : ∀ a b : Nat, (a * 2 ^ k ≥ b * 2 ^ k) = (a ≥ b) := fun a b => by
    exact propext (Nat.mul_le_mul_right_iff hk)
  have heq : ∀ a b : Nat, (a * 2 ^ k = b * 2 ^ k) = (a = b) := fun a b => by
    exact propext ⟨Nat.eq_of_mul_eq_mul_right hk, fun h => by rw [h]⟩
  have hz : (ρ * 2 ^ k > 0) = (ρ > 0) := by
    exact propext ⟨fun h => Nat.pos_of_ne_zero (fun h0 => by simp [h0] at h),
      fun h => Nat.mul_pos h hk⟩
  cases rm <;> simp only [roundUp, h, hlt, hle, heq, hz, gt_iff_lt, ge_iff_le]

/-! ## Rounding a normal magnitude of at least one -/

/-- The pattern that `round_to_integral` produces for a magnitude of at
least one with `D` fraction bits to drop. -/
theorem rti_ge1 (sp : FSpec) (rm : RM) (sg : Bool) (E F D : Nat) (hF : F < 2 ^ sp.f)
    (hE1 : sp.bias ≤ E) (hE2 : E < sp.maxExp) (hD1 : 1 ≤ D) (hDf : D ≤ sp.f)
    (hDE : D + (E - 1) = sp.fracBits) (up : Bool)
    (hup : up = roundUp rm sg ((2 ^ sp.f + F) / 2 ^ D) ((2 ^ sp.f + F) % 2 ^ D) D) :
    (E * 2 ^ sp.f + F) / 2 ^ D * 2 ^ D + up.toNat * 2 ^ D ≤ sp.maxExp * 2 ^ sp.f ∧
    (if scaledMag sp.f (((E * 2 ^ sp.f + F) / 2 ^ D * 2 ^ D + up.toNat * 2 ^ D) / 2 ^ sp.f)
        (((E * 2 ^ sp.f + F) / 2 ^ D * 2 ^ D + up.toNat * 2 ^ D) % 2 ^ sp.f) ≤ sp.maxN then
      FVal.fin sg (scaledMag sp.f (((E * 2 ^ sp.f + F) / 2 ^ D * 2 ^ D + up.toNat * 2 ^ D) / 2 ^ sp.f)
        (((E * 2 ^ sp.f + F) / 2 ^ D * 2 ^ D + up.toNat * 2 ^ D) % 2 ^ sp.f))
     else FVal.inf sg) = roundIntegral sp rm (.fin sg (scaledMag sp.f E F)) := by
  have hb1 := bias_pos sp
  have hE0 : E ≠ 0 := by omega
  have hpf := two_pow_pos sp.f
  have hpD := two_pow_pos D
  have hpk := two_pow_pos (E - 1)
  -- the pieces
  have hN : scaledMag sp.f E F = (2 ^ sp.f + F) * 2 ^ (E - 1) := by
    unfold scaledMag; rw [ite_neg' hE0]
  have hU : 2 ^ sp.fracBits = 2 ^ D * 2 ^ (E - 1) := by rw [← hDE, Nat.pow_add]
  have hq : scaledMag sp.f E F / 2 ^ sp.fracBits = (2 ^ sp.f + F) / 2 ^ D := by
    rw [hN, hU]; exact Nat.mul_div_mul_right _ _ hpk
  have hr : scaledMag sp.f E F % 2 ^ sp.fracBits = ((2 ^ sp.f + F) % 2 ^ D) * 2 ^ (E - 1) := by
    rw [hN, hU]; exact Nat.mul_mod_mul_right _ _ _
  -- the decision
  have hdec : roundUp rm sg (scaledMag sp.f E F / 2 ^ sp.fracBits)
      (scaledMag sp.f E F % 2 ^ sp.fracBits) sp.fracBits = up := by
    rw [hq, hr, ← hDE, roundUp_scale_u _ _ _ _ _ _ hD1, hup]
  have hRI : roundIntegral sp rm (.fin sg (scaledMag sp.f E F)) =
      (if ((2 ^ sp.f + F) / 2 ^ D + up.toNat) * 2 ^ D * 2 ^ (E - 1) ≤ sp.maxN then
        FVal.fin sg (((2 ^ sp.f + F) / 2 ^ D + up.toNat) * 2 ^ D * 2 ^ (E - 1))
       else FVal.inf sg) := by
    unfold roundIntegral
    dsimp only
    rw [hdec, hq, hU, Nat.mul_assoc]
  rw [hRI]
  -- the significand of the result
  have hM1 : 2 ^ sp.f ≤ (2 ^ sp.f + F) / 2 ^ D * 2 ^ D := by
    have h1 : 2 ^ sp.f = 2 ^ (sp.f - D) * 2 ^ D := by rw [← Nat.pow_add]; congr 1; omega
    have h2 : 2 ^ (sp.f - D) ≤ (2 ^ sp.f + F) / 2 ^ D := by
      rw [Nat.le_div_iff_mul_le hpD, ← h1]; omega
    calc 2 ^ sp.f = 2 ^ (sp.f - D) * 2 ^ D := h1
      _ ≤ (2 ^ sp.f + F) / 2 ^ D * 2 ^ D := Nat.mul_le_mul_right _ h2
  have hM2 : ((2 ^ sp.f + F) / 2 ^ D + up.toNat) * 2 ^ D ≤ 2 ^ (sp.f + 1) := by
    have h1 : 2 ^ (sp.f + 1) = 2 ^ (sp.f + 1 - D) * 2 ^ D := by
      rw [← Nat.pow_add]; congr 1; omega
    have h2 : (2 ^ sp.f + F) / 2 ^ D < 2 ^ (sp.f + 1 - D) := by
      rw [Nat.div_lt_iff_lt_mul hpD, ← h1, Nat.pow_succ]; omega
    have h3 := Bool.toNat_le_one up
    rw [h1]
    exact Nat.mul_le_mul_right _ (by omega)
  have hX : 2 ^ sp.f ≤ ((2 ^ sp.f + F) / 2 ^ D + up.toNat) * 2 ^ D := by
    rw [Nat.add_mul]; omega
  -- the pattern
  have hp : (E * 2 ^ sp.f + F) / 2 ^ D * 2 ^ D + up.toNat * 2 ^ D =
      (E - 1) * 2 ^ sp.f + ((2 ^ sp.f + F) / 2 ^ D + up.toNat) * 2 ^ D := by
    have h2 : 2 ^ sp.f = 2 ^ (sp.f - D) * 2 ^ D := by rw [← Nat.pow_add]; congr 1; omega
    have h1 : E * 2 ^ sp.f + F = 2 ^ D * ((E - 1) * 2 ^ (sp.f - D)) + (2 ^ sp.f + F) := by
      have : (E - 1) * 2 ^ sp.f + 2 ^ sp.f = E * 2 ^ sp.f := by
        rw [← Nat.succ_mul]; congr 1; omega
      have h3 : 2 ^ D * ((E - 1) * 2 ^ (sp.f - D)) = (E - 1) * 2 ^ sp.f := by
        rw [h2, Nat.mul_comm (2 ^ (sp.f - D)) (2 ^ D), ← Nat.mul_assoc, Nat.mul_comm (2 ^ D),
          Nat.mul_assoc]
      omega
    rw [h1, Nat.mul_add_div hpD]
    have h3 : 2 ^ D * ((E - 1) * 2 ^ (sp.f - D)) = (E - 1) * 2 ^ sp.f := by
      rw [h2, Nat.mul_comm (2 ^ (sp.f - D)) (2 ^ D), ← Nat.mul_assoc, Nat.mul_comm (2 ^ D),
        Nat.mul_assoc]
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc (E - 1), ← h2]
    omega
  rw [hp]
  have hps := pattern_scaled sp.f E (((2 ^ sp.f + F) / 2 ^ D + up.toNat) * 2 ^ D) (by omega) hX hM2
  rw [hps]
  refine ⟨?_, rfl⟩
  have : (E + 1) * 2 ^ sp.f ≤ sp.maxExp * 2 ^ sp.f := Nat.mul_le_mul_right _ (by omega)
  have h4 : (E + 1) * 2 ^ sp.f = (E - 1) * 2 ^ sp.f + 2 ^ (sp.f + 1) := by
    have : E + 1 = (E - 1) + 2 := by omega
    rw [this, Nat.add_mul, Nat.pow_succ]; omega
  omega

/-! ## Rounding a magnitude below one -/

theorem bias_lt_maxExp (sp : FSpec) : sp.bias < sp.maxExp := by
  have hb := bias_pos sp
  have hbm : sp.bias + 1 = 2 ^ (sp.e - 1) := by
    unfold FSpec.bias; have := two_pow_pos (sp.e - 1); omega
  have hmm : sp.maxExp + 1 = 2 ^ sp.e := by
    unfold FSpec.maxExp; have := two_pow_pos sp.e; omega
  have := two_pow_e sp
  omega

/-- The pattern that `round_to_integral` produces for a nonzero magnitude
below one: zero or one. -/
theorem rti_lt1 (sp : FSpec) (rm : RM) (sg : Bool) (E F : Nat) (hF : F < 2 ^ sp.f)
    (hE : E < sp.bias) (up : Bool)
    (hup : up = roundUp rm sg 0 (scaledMag sp.f E F) sp.fracBits) :
    up.toNat * (sp.bias * 2 ^ sp.f) ≤ sp.maxExp * 2 ^ sp.f ∧
    (if scaledMag sp.f ((up.toNat * (sp.bias * 2 ^ sp.f)) / 2 ^ sp.f)
        ((up.toNat * (sp.bias * 2 ^ sp.f)) % 2 ^ sp.f) ≤ sp.maxN then
      FVal.fin sg (scaledMag sp.f ((up.toNat * (sp.bias * 2 ^ sp.f)) / 2 ^ sp.f)
        ((up.toNat * (sp.bias * 2 ^ sp.f)) % 2 ^ sp.f))
     else FVal.inf sg) = roundIntegral sp rm (.fin sg (scaledMag sp.f E F)) := by
  have hb1 := bias_pos sp
  have hpf := two_pow_pos sp.f
  have hlt : scaledMag sp.f E F < 2 ^ sp.fracBits := by
    have h1 := scaledMag_lt_pow sp.f E F hF
    have h2 : 2 ^ (sp.f + E) ≤ 2 ^ sp.fracBits :=
      Nat.pow_le_pow_right (by decide) (by unfold FSpec.fracBits; omega)
    omega
  have hq : scaledMag sp.f E F / 2 ^ sp.fracBits = 0 := Nat.div_eq_of_lt hlt
  have hr : scaledMag sp.f E F % 2 ^ sp.fracBits = scaledMag sp.f E F := Nat.mod_eq_of_lt hlt
  have hRI : roundIntegral sp rm (.fin sg (scaledMag sp.f E F)) =
      (if up.toNat * 2 ^ sp.fracBits ≤ sp.maxN then FVal.fin sg (up.toNat * 2 ^ sp.fracBits)
       else FVal.inf sg) := by
    unfold roundIntegral
    dsimp only
    rw [hq, hr, ← hup, Nat.zero_add]
  rw [hRI]
  have hU : 2 ^ sp.fracBits = scaledMag sp.f sp.bias 0 := by
    unfold scaledMag
    rw [ite_neg' (by omega), Nat.add_zero, ← Nat.pow_add]
    unfold FSpec.fracBits; congr 1; omega
  cases up
  · simp only [Bool.toNat_false, Nat.zero_mul, Nat.zero_div, Nat.zero_mod]
    refine ⟨Nat.zero_le _, ?_⟩
    simp only [scaledMag, ite_true, Nat.zero_le, ite_true]
  · simp only [Bool.toNat_true, Nat.one_mul]
    have hd := div_mod_pat sp.f sp.bias 0 (by omega)
    rw [Nat.add_zero] at hd
    obtain ⟨h1, h2⟩ := hd
    refine ⟨Nat.mul_le_mul_right _ (Nat.le_of_lt (bias_lt_maxExp sp)), ?_⟩
    rw [h1, h2, ← hU]

/-! ## The bits the code reads -/

theorem bias_odd (sp : FSpec) : sp.bias % 2 = 1 := by
  have hbm : sp.bias + 1 = 2 ^ (sp.e - 1) := by
    unfold FSpec.bias; have := two_pow_pos (sp.e - 1); omega
  have h2 : 2 ^ (sp.e - 1) = 2 * 2 ^ (sp.e - 2) := by
    rw [← Nat.pow_succ']; congr 1; have := sp.he; omega
  omega

theorem bit_iff (n k : Nat) : n / 2 ^ k % 2 = 1 ↔ 2 ^ k ≤ n % 2 ^ (k + 1) := by
  rw [Nat.pow_succ, Nat.mod_mul]
  have h1 := Nat.mod_lt n (two_pow_pos k)
  have h2 : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
  constructor
  · intro h; rw [h]; omega
  · intro h
    have : 2 ^ k * (n / 2 ^ k % 2) ≥ 2 ^ k - n % 2 ^ k := by omega
    have h3 : n / 2 ^ k % 2 ≠ 0 := by
      intro h0; rw [h0] at h; simp at h; omega
    omega

/-- The bits of `round_to_integral` for a pattern of at least one. -/
theorem ge1_bits (f E F D : Nat) (hF : F < 2 ^ f) (hE : 1 ≤ E) (hD1 : 1 ≤ D) (hDf : D ≤ f)
    (hodd : D = f → (E - 1) % 2 = 0) :
    (E * 2 ^ f + F) / 2 ^ D % 2 = ((2 ^ f + F) / 2 ^ D) % 2 ∧
    ((E * 2 ^ f + F) / 2 ^ (D - 1) % 2 = 1 ↔ 2 ^ (D - 1) ≤ (2 ^ f + F) % 2 ^ D) ∧
    (E * 2 ^ f + F) % 2 ^ (D - 1) = (2 ^ f + F) % 2 ^ (D - 1) := by
  have hpD := two_pow_pos D
  have hpD1 := two_pow_pos (D - 1)
  have hp : E * 2 ^ f + F = (E - 1) * 2 ^ f + (2 ^ f + F) := by
    have : (E - 1) * 2 ^ f + 2 ^ f = E * 2 ^ f := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega
  have h2 : ∀ j, j ≤ f → (E - 1) * 2 ^ f = (E - 1) * 2 ^ (f - j) * 2 ^ j := by
    intro j hj
    rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  refine ⟨?_, ?_, ?_⟩
  · have e1 : (E * 2 ^ f + F) / 2 ^ D = (E - 1) * 2 ^ (f - D) + (2 ^ f + F) / 2 ^ D := by
      rw [hp, h2 D hDf, Nat.add_comm _ ((2 ^ f + F)), Nat.add_mul_div_right _ _ hpD, Nat.add_comm]
    have e2 : (E - 1) * 2 ^ (f - D) % 2 = 0 := by
      by_cases h : D = f
      · subst h; simp; exact hodd rfl
      · have : 2 ^ (f - D) = 2 * 2 ^ (f - D - 1) := by
          rw [← Nat.pow_succ']; congr 1; omega
        rw [this, ← Nat.mul_assoc, Nat.mul_comm (E - 1) 2, Nat.mul_assoc]; simp
    rw [e1]; omega
  · have e1 : (E * 2 ^ f + F) / 2 ^ (D - 1) =
        (E - 1) * 2 ^ (f - (D - 1)) + (2 ^ f + F) / 2 ^ (D - 1) := by
      rw [hp, h2 (D - 1) (by omega), Nat.add_comm _ ((2 ^ f + F)),
        Nat.add_mul_div_right _ _ hpD1, Nat.add_comm]
    have e2 : (E - 1) * 2 ^ (f - (D - 1)) % 2 = 0 := by
      have : 2 ^ (f - (D - 1)) = 2 * 2 ^ (f - (D - 1) - 1) := by
        rw [← Nat.pow_succ']; congr 1; omega
      rw [this, ← Nat.mul_assoc, Nat.mul_comm (E - 1) 2, Nat.mul_assoc]; simp
    have e3 := bit_iff (2 ^ f + F) (D - 1)
    have e4 : D - 1 + 1 = D := by omega
    rw [e4] at e3
    rw [e1, ← e3]; omega
  · rw [hp, h2 (D - 1) (by omega), Nat.add_comm _ ((2 ^ f + F))]
    exact Nat.add_mul_mod_self_right _ _ _

/-- The pattern of `0.5`: `(bias - 1) * 2^f`, or `2^(f-1)` if that is
subnormal (`e = 2`). -/
def halfVal (sp : FSpec) : Nat := if 2 ≤ sp.bias then (sp.bias - 1) * 2 ^ sp.f else 2 ^ (sp.f - 1)

theorem half_scaled (sp : FSpec) :
    scaledMag sp.f (halfVal sp / 2 ^ sp.f) (halfVal sp % 2 ^ sp.f) = 2 ^ (sp.fracBits - 1) := by
  have hb1 := bias_pos sp
  have hpf := two_pow_pos sp.f
  unfold halfVal
  by_cases h : 2 ≤ sp.bias
  · rw [ite_pos' h]
    obtain ⟨h1, h2⟩ := div_mod_pat sp.f (sp.bias - 1) 0 (by omega)
    rw [Nat.add_zero] at h1 h2
    rw [h1, h2]
    unfold scaledMag
    rw [ite_neg' (by omega), Nat.add_zero, ← Nat.pow_add]
    congr 1; unfold FSpec.fracBits; omega
  · rw [ite_neg' h]
    have hb : sp.bias = 1 := by omega
    have hlt : 2 ^ (sp.f - 1) < 2 ^ sp.f :=
      Nat.pow_lt_pow_right (by decide) (by have := sp.hf; omega)
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    unfold scaledMag
    rw [ite_pos' rfl]
    congr 1; unfold FSpec.fracBits; omega

theorem lt1_cmp (sp : FSpec) (E F : Nat) (hF : F < 2 ^ sp.f) :
    (E * 2 ^ sp.f + F < halfVal sp ↔ scaledMag sp.f E F < 2 ^ (sp.fracBits - 1)) ∧
    (E * 2 ^ sp.f + F = halfVal sp ↔ scaledMag sp.f E F = 2 ^ (sp.fracBits - 1)) := by
  have hpf := two_pow_pos sp.f
  have hm := Nat.mod_lt (halfVal sp) hpf
  have hd := Nat.mod_add_div (halfVal sp) (2 ^ sp.f)
  have e : halfVal sp = halfVal sp % 2 ^ sp.f + 2 ^ sp.f * (halfVal sp / 2 ^ sp.f) := hd.symm
  rw [← half_scaled sp]
  have hc : E * 2 ^ sp.f = 2 ^ sp.f * E := Nat.mul_comm _ _
  constructor
  · rw [← scaledMag_lt_iff (by omega) hm]
    constructor <;> intro h <;> omega
  · rw [← scaledMag_eq_iff (by omega) hm]
    constructor <;> intro h <;> omega

/-- The bits of `round_to_integral` for a magnitude below one. -/
theorem lt1_bits (sp : FSpec) (E F : Nat) (hF : F < 2 ^ sp.f) (hE : E < sp.bias)
    (hnz : ¬(E = 0 ∧ F = 0)) :
    scaledMag sp.f E F < 2 ^ sp.fracBits ∧
    decide (¬ E * 2 ^ sp.f + F < halfVal sp) = decide (2 ^ (sp.fracBits - 1) ≤ scaledMag sp.f E F) ∧
    decide (¬ E * 2 ^ sp.f + F = halfVal sp) =
      decide (scaledMag sp.f E F % 2 ^ (sp.fracBits - 1) ≠ 0) := by
  have hb1 := bias_pos sp
  have hfb := fracBits_pos sp
  have hlt : scaledMag sp.f E F < 2 ^ sp.fracBits := by
    have h1 := scaledMag_lt_pow sp.f E F hF
    have h2 : 2 ^ (sp.f + E) ≤ 2 ^ sp.fracBits :=
      Nat.pow_le_pow_right (by decide) (by unfold FSpec.fracBits; omega)
    omega
  have hpos : 0 < scaledMag sp.f E F := by
    rcases Nat.eq_zero_or_pos (scaledMag sp.f E F) with h | h
    · exfalso; exact hnz ((scaledMag_eq_zero _ _ _).mp h)
    · exact h
  obtain ⟨c1, c2⟩ := lt1_cmp sp E F hF
  have hH : 2 ^ sp.fracBits = 2 * 2 ^ (sp.fracBits - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  refine ⟨hlt, ?_, ?_⟩
  · simp only [c1]
    by_cases h : scaledMag sp.f E F < 2 ^ (sp.fracBits - 1) <;> simp [h]
    omega
  · simp only [c2]
    by_cases h1 : scaledMag sp.f E F < 2 ^ (sp.fracBits - 1)
    · have : scaledMag sp.f E F % 2 ^ (sp.fracBits - 1) = scaledMag sp.f E F :=
        Nat.mod_eq_of_lt h1
      rw [this]; simp; omega
    · have : scaledMag sp.f E F % 2 ^ (sp.fracBits - 1) =
          scaledMag sp.f E F - 2 ^ (sp.fracBits - 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this]
      by_cases h2 : scaledMag sp.f E F = 2 ^ (sp.fracBits - 1) <;> simp [h2] <;> omega

/-! ## The two cases -/

theorem rti_case_ge1 (sp : FSpec) (rm : RM) (sg : Bool) (E F D : Nat) (hF : F < 2 ^ sp.f)
    (hE1 : sp.bias ≤ E) (hE2 : E < sp.maxExp) (hD1 : 1 ≤ D) (hDf : D ≤ sp.f)
    (hDE : D + (E - 1) = sp.fracBits) (hodd : D = sp.f → (E - 1) % 2 = 0)
    (inc lsbB rbitB stickyB : Bool)
    (hl : lsbB = decide ((E * 2 ^ sp.f + F) / 2 ^ D % 2 = 1))
    (hr : rbitB = decide ((E * 2 ^ sp.f + F) / 2 ^ (D - 1) % 2 = 1))
    (hs : stickyB = decide ((E * 2 ^ sp.f + F) % 2 ^ (D - 1) ≠ 0))
    (hinc : inc = roundUpC rm sg lsbB rbitB stickyB) :
    (E * 2 ^ sp.f + F) / 2 ^ D * 2 ^ D + inc.toNat * 2 ^ D ≤ sp.maxExp * 2 ^ sp.f ∧
    (if scaledMag sp.f (((E * 2 ^ sp.f + F) / 2 ^ D * 2 ^ D + inc.toNat * 2 ^ D) / 2 ^ sp.f)
        (((E * 2 ^ sp.f + F) / 2 ^ D * 2 ^ D + inc.toNat * 2 ^ D) % 2 ^ sp.f) ≤ sp.maxN then
      FVal.fin sg (scaledMag sp.f (((E * 2 ^ sp.f + F) / 2 ^ D * 2 ^ D + inc.toNat * 2 ^ D) / 2 ^ sp.f)
        (((E * 2 ^ sp.f + F) / 2 ^ D * 2 ^ D + inc.toNat * 2 ^ D) % 2 ^ sp.f))
     else FVal.inf sg) = roundIntegral sp rm (.fin sg (scaledMag sp.f E F)) := by
  have hE0 : 1 ≤ E := by have := bias_pos sp; omega
  obtain ⟨b1, b2, b3⟩ := ge1_bits sp.f E F D hF hE0 hD1 hDf hodd
  have hρ : (2 ^ sp.f + F) % 2 ^ D < 2 ^ D := Nat.mod_lt _ (two_pow_pos D)
  have hup : inc = roundUp rm sg ((2 ^ sp.f + F) / 2 ^ D) ((2 ^ sp.f + F) % 2 ^ D) D := by
    rw [hinc]
    refine roundUpC_eq rm sg _ _ D hD1 hρ lsbB rbitB stickyB ?_ ?_ ?_
    · rw [hl, b1]
    · rw [hr]; simp only [b2]
    · rw [hs, b3, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.sub_le D 1))]
  exact rti_ge1 sp rm sg E F D hF hE1 hE2 hD1 hDf hDE inc hup

theorem rti_case_lt1 (sp : FSpec) (rm : RM) (sg : Bool) (E F : Nat) (hF : F < 2 ^ sp.f)
    (hE : E < sp.bias) (hnz : ¬(E = 0 ∧ F = 0)) (inc rbitB stickyB : Bool)
    (hr : rbitB = decide (¬ E * 2 ^ sp.f + F < halfVal sp))
    (hs : stickyB = decide (¬ E * 2 ^ sp.f + F = halfVal sp))
    (hinc : inc = roundUpC rm sg false rbitB stickyB) :
    inc.toNat * (sp.bias * 2 ^ sp.f) ≤ sp.maxExp * 2 ^ sp.f ∧
    (if scaledMag sp.f ((inc.toNat * (sp.bias * 2 ^ sp.f)) / 2 ^ sp.f)
        ((inc.toNat * (sp.bias * 2 ^ sp.f)) % 2 ^ sp.f) ≤ sp.maxN then
      FVal.fin sg (scaledMag sp.f ((inc.toNat * (sp.bias * 2 ^ sp.f)) / 2 ^ sp.f)
        ((inc.toNat * (sp.bias * 2 ^ sp.f)) % 2 ^ sp.f))
     else FVal.inf sg) = roundIntegral sp rm (.fin sg (scaledMag sp.f E F)) := by
  obtain ⟨hlt, h1, h2⟩ := lt1_bits sp E F hF hE hnz
  have hfb := fracBits_pos sp
  have hup : inc = roundUp rm sg 0 (scaledMag sp.f E F) sp.fracBits := by
    rw [hinc]
    exact roundUpC_eq rm sg 0 _ sp.fracBits hfb hlt false rbitB stickyB (by simp)
      (by rw [hr, h1]) (by rw [hs, h2])
  exact rti_lt1 sp rm sg E F hF hE inc hup

/-- A pattern of `width` bits with the value `sign * 2^(f+e) + p'` decodes
to `p'`. -/
theorem decode_of_val (sp : FSpec) (bs : List Bool) (sg : Bool) (p' : Nat)
    (hlen : bs.length = sp.width) (hv : val bs = sg.toNat * 2 ^ (sp.f + sp.e) + p')
    (hp : p' ≤ sp.maxExp * 2 ^ sp.f) :
    decode sp bs = if scaledMag sp.f (p' / 2 ^ sp.f) (p' % 2 ^ sp.f) ≤ sp.maxN then
      .fin sg (scaledMag sp.f (p' / 2 ^ sp.f) (p' % 2 ^ sp.f)) else .inf sg := by
  have hpf := two_pow_pos sp.f
  have hpe := two_pow_pos sp.e
  have hm : sp.maxExp < 2 ^ sp.e := by unfold FSpec.maxExp; omega
  have hpl : p' < 2 ^ (sp.f + sp.e) := by
    have h1 : sp.maxExp * 2 ^ sp.f < 2 ^ sp.e * 2 ^ sp.f := Nat.mul_lt_mul_of_pos_right hm hpf
    rw [Nat.pow_add, Nat.mul_comm (2 ^ sp.f)]
    omega
  have hdiv : p' / 2 ^ sp.f < 2 ^ sp.e := by
    rw [Nat.div_lt_iff_lt_mul hpf, ← Nat.pow_add, Nat.add_comm sp.e]; exact hpl
  have hpow : 2 ^ (sp.f + sp.e) = 2 ^ sp.f * 2 ^ sp.e := Nat.pow_add _ _ _
  have hv' : val bs = 2 ^ sp.f * (sg.toNat * 2 ^ sp.e) + p' := by
    rw [hv, hpow, Nat.mul_left_comm]
  refine decode_pat sp bs (p' / 2 ^ sp.f) (p' % 2 ^ sp.f) sg ?_ ?_ ?_
    (Nat.mod_lt _ hpf) ?_ ?_
  · unfold expField
    rw [val_take, val_drop, hv', Nat.mul_add_div hpf, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hdiv]
  · unfold fracField
    rw [val_take, hv', Nat.mul_add_mod]
  · unfold signField
    obtain ⟨L, b, hb⟩ : ∃ L b, bs = L ++ [b] := by
      rcases eq_nil_or_concat' bs with h | h
      · subst h; simp [FSpec.width] at hlen
      · exact h
    have hL : L.length = sp.f + sp.e := by
      subst hb; simp [FSpec.width] at hlen; omega
    have hvL := val_concat L b
    have hlt := val_lt L
    rw [hL] at hlt
    rw [hb, msb_concat]
    rw [hb, hvL, hL] at hv
    cases b <;> cases sg <;> simp at hv ⊢ <;> omega
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hp)
  · intro h
    have : p' = sp.maxExp * 2 ^ sp.f := by
      have h1 := Nat.div_mul_le_self p' (2 ^ sp.f)
      have h2 := Nat.mod_add_div p' (2 ^ sp.f)
      rw [h, Nat.mul_comm] at h2
      have h3 := Nat.mod_lt p' hpf
      rw [Nat.mul_comm] at h1
      omega
    rw [this, Nat.mul_mod_left]

/-! ## Adding the sign bit -/

theorem pow_split (K J : Nat) (h : J ≤ K) : 2 ^ K = 2 ^ (K - J) * 2 ^ J := by
  rw [← Nat.pow_add]; congr 1; omega

theorem div_add_pow_mul (p s K J : Nat) (hJK : J ≤ K) :
    (p + 2 ^ K * s) / 2 ^ J = p / 2 ^ J + 2 ^ (K - J) * s := by
  have h : 2 ^ K * s = 2 ^ (K - J) * s * 2 ^ J := by
    rw [pow_split K J hJK, Nat.mul_right_comm]
  rw [h, Nat.add_mul_div_right _ _ (two_pow_pos J)]

theorem div_add_pow_parity (p s K J : Nat) (hJK : J < K) :
    (p + 2 ^ K * s) / 2 ^ J % 2 = p / 2 ^ J % 2 := by
  rw [div_add_pow_mul p s K J (by omega)]
  have h : 2 ^ (K - J) = 2 * 2 ^ (K - J - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  rw [h, Nat.mul_assoc]
  omega

theorem mod_add_pow_mul (p s K J : Nat) (hJK : J ≤ K) :
    (p + 2 ^ K * s) % 2 ^ J = p % 2 ^ J := by
  have h : 2 ^ K * s = 2 ^ J * (2 ^ (K - J) * s) := by
    rw [pow_split K J hJK, Nat.mul_comm (2 ^ (K - J)) (2 ^ J), Nat.mul_assoc]
  rw [h, Nat.add_mul_mod_self_left]

theorem div_clear_add (p s K D : Nat) (hDK : D ≤ K) :
    (p + 2 ^ K * s) / 2 ^ D * 2 ^ D = p / 2 ^ D * 2 ^ D + 2 ^ K * s := by
  rw [div_add_pow_mul p s K D hDK, Nat.add_mul, Nat.mul_right_comm, ← pow_split K D hDK]

end Floatbv
