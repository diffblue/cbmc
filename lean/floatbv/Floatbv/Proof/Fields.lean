/-
Module: Fields and classification

`exponentAllOnes_enc`, `exponentAllZeros_enc`, `fractionAllZeros_enc`,
`fIsNaN_enc`, `fIsInfinity_enc`, `fIsSignedInf_enc`, `fIsZero_enc`,
`fIsNormal_enc`: each test is true exactly for the patterns its name says.
`decode_fNegate`, `decode_fAbs`: `negate` and `abs` act on the value.
-/

import Floatbv.Impl.Classify

namespace Floatbv

open Flattening

variable (P : PropIface) (sp : FSpec)

/-! ## The fields of a pattern -/

/-- A pattern has `width` bits. -/
def WF (src : Bv) : Prop := src.length = sp.width

theorem fracField_eq (σ : Asg) (src : Bv) :
    fracField sp (bits σ src) = toNat σ (src.take sp.f) := by
  simp [fracField, toNat, bits, List.map_take]

theorem expField_eq (σ : Asg) (src : Bv) :
    expField sp (bits σ src) = toNat σ (expBits sp src) := by
  simp [expField, expBits, toNat, bits, List.map_take, List.map_drop]

theorem signField_eq (σ : Asg) (src : Bv) (h : src ≠ []) :
    signField (bits σ src) = (fSignBit src).eval σ := by
  obtain ⟨L, m, rfl⟩ := concat_of_ne_nil h
  simp [signField, fSignBit, signBit_concat, msb]

theorem length_expBits (src : Bv) (h : WF sp src) : (expBits sp src).length = sp.e := by
  unfold WF FSpec.width at h; simp [expBits]; omega

theorem length_take_f (src : Bv) (h : WF sp src) : (src.take sp.f).length = sp.f := by
  unfold WF FSpec.width at h; simp; omega

theorem fracField_lt (σ : Asg) (src : Bv) (h : WF sp src) :
    fracField sp (bits σ src) < 2 ^ sp.f := by
  rw [fracField_eq]; have := toNat_lt σ (src.take sp.f); rwa [length_take_f sp src h] at this

theorem expField_lt (σ : Asg) (src : Bv) (h : WF sp src) :
    expField sp (bits σ src) < 2 ^ sp.e := by
  rw [expField_eq]; have := toNat_lt σ (expBits sp src); rwa [length_expBits sp src h] at this

/-- All bits but the sign, as a number: `F + 2^f * E`. -/
theorem toNat_dropLast (σ : Asg) (src : Bv) (h : WF sp src) :
    toNat σ src.dropLast = fracField sp (bits σ src) + 2 ^ sp.f * expField sp (bits σ src) := by
  rw [fracField_eq, expField_eq]
  unfold WF FSpec.width at h
  unfold expBits
  rw [List.dropLast_eq_take, h, show sp.f + sp.e + 1 - 1 = sp.f + sp.e by omega,
    toNat_take, toNat_take, toNat_take, toNat_drop, Nat.pow_add, Nat.mod_mul]

theorem below_expBits {n : Nat} {src : Bv} (h : HasBelow.below n src) :
    HasBelow.below n (expBits sp src) :=
  fun l hl => h l (List.mem_of_mem_drop (List.mem_of_mem_take hl))

theorem below_take {n k : Nat} {src : Bv} (h : HasBelow.below n src) :
    HasBelow.below n (src.take k) := fun l hl => h l (List.mem_of_mem_take hl)

theorem below_dropLast {n : Nat} {src : Bv} (h : HasBelow.below n src) :
    HasBelow.below n src.dropLast := fun l hl =>
  h l (List.mem_of_mem_take (by rw [← List.dropLast_eq_take]; exact hl))

theorem below_fSignBit {n : Nat} {src : Bv} (h : HasBelow.below n src) :
    (fSignBit src).Below n := by
  unfold fSignBit signBit
  rw [List.getLastD_eq_getLast?]
  cases hs : src.getLast? with
  | none => trivial
  | some x => exact h x (List.mem_of_getLast? hs)

/-! ## The tests -/

theorem exponentAllOnes_enc {s : P.St} {src : Bv} (hw : WF sp src)
    (hb : HasBelow.below (P.next s) src) :
    Encodes P s (exponentAllOnes P sp src s) (fun _ => True)
      (fun σ o => o.eval σ = decide (expField sp (bits σ src) = sp.maxExp)) := by
  refine (isAllOnes_enc P (below_expBits sp hb)).mono fun σ _ e => ?_
  rw [e, expField_eq, length_expBits sp src hw]
  unfold FSpec.maxExp
  have := two_pow_pos sp.e
  simp only [decide_eq_decide]
  omega

theorem exponentAllZeros_enc {s : P.St} {src : Bv} (hb : HasBelow.below (P.next s) src) :
    Encodes P s (exponentAllZeros P sp src s) (fun _ => True)
      (fun σ o => o.eval σ = decide (expField sp (bits σ src) = 0)) := by
  refine (isZero_enc P (below_expBits sp hb)).mono fun σ _ e => ?_
  rw [e, expField_eq]

theorem fractionAllZeros_enc {s : P.St} {src : Bv} (hb : HasBelow.below (P.next s) src) :
    Encodes P s (fractionAllZeros P sp src s) (fun _ => True)
      (fun σ o => o.eval σ = decide (fracField sp (bits σ src) = 0)) := by
  refine (isZero_enc P (below_take hb)).mono fun σ _ e => ?_
  rw [e, fracField_eq]

theorem decode_isNaN (bs : List Bool) :
    (decode sp bs).isNaN = (decide (expField sp bs = sp.maxExp) && !decide (fracField sp bs = 0)) := by
  unfold decode
  by_cases h1 : expField sp bs = sp.maxExp <;> by_cases h2 : fracField sp bs = 0 <;>
    simp [h1, h2, FVal.isNaN]

theorem decode_isInf (bs : List Bool) :
    (decode sp bs).isInf = (decide (expField sp bs = sp.maxExp) && decide (fracField sp bs = 0)) := by
  unfold decode
  by_cases h1 : expField sp bs = sp.maxExp <;> by_cases h2 : fracField sp bs = 0 <;>
    simp [h1, h2, FVal.isInf]

theorem fIsNaN_enc {s : P.St} {src : Bv} (hw : WF sp src)
    (hb : HasBelow.below (P.next s) src) :
    Encodes P s (fIsNaN P sp src s) (fun _ => True)
      (fun σ o => o.eval σ = (decodeBv sp σ src).isNaN) := by
  unfold fIsNaN
  refine Encodes.bind (exponentAllOnes_enc P sp hw hb) fun l1 b1 => ?_
  refine Encodes.bind (fractionAllZeros_enc P sp (HasBelow.mono l1 hb)) fun l2 b2 => ?_
  refine (P.land_enc (b1.mono l2) (Lit.below_not.mpr b2)).mono fun σ _ e3 e2 e1 => ?_
  rw [e3, Lit.eval_not, e2, e1, decodeBv, decode_isNaN]

theorem fIsInfinity_enc {s : P.St} {src : Bv} (hw : WF sp src)
    (hb : HasBelow.below (P.next s) src) :
    Encodes P s (fIsInfinity P sp src s) (fun _ => True)
      (fun σ o => o.eval σ = (decodeBv sp σ src).isInf) := by
  unfold fIsInfinity
  refine Encodes.bind (exponentAllOnes_enc P sp hw hb) fun l1 b1 => ?_
  refine Encodes.bind (fractionAllZeros_enc P sp (HasBelow.mono l1 hb)) fun l2 b2 => ?_
  refine (P.land_enc (b1.mono l2) b2).mono fun σ _ e3 e2 e1 => ?_
  rw [e3, e2, e1, decodeBv, decode_isInf]

theorem WF.ne_nil {src : Bv} (h : WF sp src) : src ≠ [] := by
  intro h0; rw [h0] at h; unfold WF FSpec.width at h; simp at h

theorem fIsSignedInf_enc (neg : Bool) {s : P.St} {src : Bv} (hw : WF sp src)
    (hb : HasBelow.below (P.next s) src) :
    Encodes P s (fIsSignedInf P sp neg src s) (fun _ => True)
      (fun σ o => o.eval σ = decide (decodeBv sp σ src = FVal.inf neg)) := by
  unfold fIsSignedInf
  have hsb := below_fSignBit hb
  refine Encodes.bind (exponentAllOnes_enc P sp hw hb) fun l1 b1 => ?_
  refine Encodes.bind (fractionAllZeros_enc P sp (HasBelow.mono l1 hb)) fun l2 b2 => ?_
  refine (P.landL_enc (l := [_, _, _]) ?_).mono fun σ _ e3 e2 e1 => ?_
  · simp only [HasBelow.list_cons, HasBelow.list_nil, and_true, HasBelow.lit_iff]
    refine ⟨?_, b1.mono l2, b2⟩
    cases neg
    · exact Lit.below_not.mpr (hsb.mono (Nat.le_trans l1 l2))
    · exact hsb.mono (Nat.le_trans l1 l2)
  · rw [e3]
    simp only [List.all_cons, List.all_nil, Bool.and_true, e2, e1]
    have hs := signField_eq σ src (WF.ne_nil sp hw)
    cases neg <;> simp only [ite_true, ite_false, Bool.false_eq_true, Lit.eval_not] <;>
      rw [← hs]
    all_goals
      unfold decodeBv decode
      by_cases h1 : expField sp (bits σ src) = sp.maxExp <;>
        by_cases h2 : fracField sp (bits σ src) = 0 <;>
        cases signField (bits σ src) <;> simp [h1, h2]

/-- The scaled magnitude is zero only for a zero exponent and fraction. -/
theorem scaledMag_eq_zero (f E F : Nat) : scaledMag f E F = 0 ↔ E = 0 ∧ F = 0 := by
  unfold scaledMag
  split
  · next h => simp [h]
  · next h =>
    have : 0 < (2 ^ f + F) * 2 ^ (E - 1) :=
      Nat.mul_pos (by have := two_pow_pos f; omega) (two_pow_pos _)
    constructor
    · intro h0; omega
    · intro h0; exact absurd h0.1 h

theorem maxExp_pos : 0 < sp.maxExp := by
  unfold FSpec.maxExp
  have : 2 ^ 2 ≤ 2 ^ sp.e := Nat.pow_le_pow_right (by decide) sp.he
  omega

theorem fIsZero_enc {s : P.St} {src : Bv} (hw : WF sp src)
    (hb : HasBelow.below (P.next s) src) :
    Encodes P s (fIsZero P src s) (fun _ => True)
      (fun σ o => o.eval σ = (decodeBv sp σ src).isZero) := by
  refine (isZero_enc P (below_dropLast hb)).mono fun σ _ e => ?_
  rw [e, toNat_dropLast sp σ src hw]
  have hm := maxExp_pos sp
  unfold decodeBv decode
  generalize expField sp (bits σ src) = E
  generalize fracField sp (bits σ src) = F
  by_cases hE : E = sp.maxExp
  · subst hE
    have h0 : 2 ^ sp.f * sp.maxExp ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (two_pow_pos sp.f) hm)
    by_cases hF : F = 0 <;> simp [h0, hF, FVal.isZero]
  · simp only [hE, ite_false]
    have : (F + 2 ^ sp.f * E = 0) ↔ (E = 0 ∧ F = 0) := by
      constructor
      · intro h
        have : 2 ^ sp.f * E = 0 := by omega
        rcases Nat.mul_eq_zero.mp this with h' | h'
        · exact absurd h' (Nat.ne_of_gt (two_pow_pos _))
        · omega
      · rintro ⟨rfl, rfl⟩; rfl
    simp only [FVal.isZero]
    cases hN : scaledMag sp.f E F with
    | zero =>
      rw [scaledMag_eq_zero] at hN; simp [hN]
    | succ k =>
      have : ¬(E = 0 ∧ F = 0) := by rw [← scaledMag_eq_zero, hN]; omega
      simp_all

theorem fIsNormal_enc {s : P.St} {src : Bv} (hw : WF sp src)
    (hb : HasBelow.below (P.next s) src) :
    Encodes P s (fIsNormal P sp src s) (fun _ => True)
      (fun σ o => o.eval σ = decide (expField sp (bits σ src) ≠ 0 ∧
        expField sp (bits σ src) ≠ sp.maxExp)) := by
  unfold fIsNormal
  refine Encodes.bind (exponentAllZeros_enc P sp hb) fun l1 b1 => ?_
  refine Encodes.bind (exponentAllOnes_enc P sp hw (HasBelow.mono l1 hb)) fun l2 b2 => ?_
  refine (P.land_enc (Lit.below_not.mpr (b1.mono l2)) (Lit.below_not.mpr b2)).mono
    fun σ _ e3 e2 e1 => ?_
  rw [e3, Lit.eval_not, Lit.eval_not, e2, e1]
  by_cases h1 : expField sp (bits σ src) = 0 <;>
    by_cases h2 : expField sp (bits σ src) = sp.maxExp <;> simp [h1, h2]

/-! ## `negate` and `abs` -/

/-- IEEE negation: flips the sign, also of NaN, which has none. -/
def FVal.neg : FVal → FVal
  | .nan => .nan
  | .inf s => .inf (!s)
  | .fin s N => .fin (!s) N

/-- IEEE absolute value. -/
def FVal.abs : FVal → FVal
  | .nan => .nan
  | .inf _ => .inf false
  | .fin _ N => .fin false N

/-- Replace the sign of a value. -/
def FVal.withSign (t : Bool) : FVal → FVal
  | .nan => .nan
  | .inf _ => .inf t
  | .fin _ N => .fin t N

theorem decode_concat (σ : Asg) (L : Bv) (m : Lit) (hL : L.length = sp.f + sp.e) :
    decodeBv sp σ (L ++ [m]) = (decode sp (bits σ L ++ [false])).withSign (m.eval σ) := by
  have hf : fracField sp (bits σ (L ++ [m])) = fracField sp (bits σ L ++ [false]) := by
    simp only [fracField, bits_append, bits_cons, bits_nil]
    rw [List.take_append_of_le_length (by simp; omega),
      List.take_append_of_le_length (by simp; omega)]
  have he : expField sp (bits σ (L ++ [m])) = expField sp (bits σ L ++ [false]) := by
    simp only [expField, bits_append, bits_cons, bits_nil]
    rw [List.drop_append_of_le_length (by simp; omega),
      List.drop_append_of_le_length (by simp; omega),
      List.take_append_of_le_length (by simp; omega),
      List.take_append_of_le_length (by simp; omega)]
  unfold decodeBv decode
  rw [hf, he]
  have hs : signField (bits σ (L ++ [m])) = m.eval σ := by
    simp [signField, msb]
  rw [hs]
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem decode_fNegate (σ : Asg) (src : Bv) (hw : WF sp src) :
    decodeBv sp σ (fNegate src) = (decodeBv sp σ src).neg := by
  obtain ⟨L, m, rfl⟩ := concat_of_ne_nil (WF.ne_nil sp hw)
  have hL : L.length = sp.f + sp.e := by unfold WF FSpec.width at hw; simp at hw; omega
  unfold fNegate fSignBit
  rw [signBit_concat, dropLast_concat', decode_concat sp σ L _ hL, decode_concat sp σ L _ hL]
  simp only [Lit.eval_not]
  cases decode sp (bits σ L ++ [false]) <;> rfl

theorem decode_fAbs (σ : Asg) (src : Bv) (hw : WF sp src) :
    decodeBv sp σ (fAbs src) = (decodeBv sp σ src).abs := by
  obtain ⟨L, m, rfl⟩ := concat_of_ne_nil (WF.ne_nil sp hw)
  have hL : L.length = sp.f + sp.e := by unfold WF FSpec.width at hw; simp at hw; omega
  unfold fAbs
  rw [dropLast_concat', decode_concat sp σ L _ hL, decode_concat sp σ L _ hL]
  simp only [Lit.eval_const]
  cases decode sp (bits σ L ++ [false]) <;> rfl

end Floatbv
