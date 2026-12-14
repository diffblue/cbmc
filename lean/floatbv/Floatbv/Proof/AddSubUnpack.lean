/-
Module: What `add_sub` needs from `unpack`

`unpack_cases`: the facts about an unpacked operand that `addSubCore_enc`
asks for, read off `UnpackSpec`: NaN and infinity flags are the decoded
value's; for a finite value the unpacked fraction and exponent give the
scaled magnitude `N = F * 2^(E - (1 - bias))`, the exponent is at least
`1 - bias`, and above it the hidden bit is set.
`addSub_bridge`: rounding the exact sum of two such operands is rounding
`addExact` of the decoded values.
-/

import Floatbv.Proof.AddSubCoreEnc
import Floatbv.Proof.Unpack

namespace Floatbv

open Flattening

variable (sp : FSpec)

theorem unpack_cases {σ : Asg} {src : Bv} {u : UFloat} (hU : UnpackSpec sp σ src u) :
    (u.NaN.eval σ = true → decodeBv sp σ src = FVal.nan) ∧
    (u.NaN.eval σ = false → u.infinity.eval σ = true →
      decodeBv sp σ src = FVal.inf (u.sign.eval σ)) ∧
    (u.NaN.eval σ = false → u.infinity.eval σ = false →
      ∃ N, decodeBv sp σ src = FVal.fin (u.sign.eval σ) N ∧
        (N : Int) = (toNat σ u.fraction : Int) * 2 ^ (toInt σ u.exponent - (1 - (sp.bias : Int))).toNat ∧
        1 - (sp.bias : Int) ≤ toInt σ u.exponent ∧
        (1 - (sp.bias : Int) < toInt σ u.exponent → 2 ^ sp.f ≤ toNat σ u.fraction)) := by
  have hn := hU.nan
  have hi := hU.inf
  have hs := hU.sign
  have hdec : decodeBv sp σ src = decode sp (bits σ src) := rfl
  have hev := hU.exponent_val
  have hfv := hU.fraction_val
  unfold expVal at hev
  have hb1 := sp.bias_pos
  simp only [decodeBv, decode, scaledMag] at *
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [h] at hn
    by_cases hE : expField sp (bits σ src) = sp.maxExp <;>
    by_cases hF : fracField sp (bits σ src) = 0 <;>
    simp [hE, hF, FVal.isNaN] at hn ⊢
  · intro h1 h2
    rw [h1] at hn; rw [h2] at hi
    rw [hs]
    by_cases hE : expField sp (bits σ src) = sp.maxExp <;>
    by_cases hF : fracField sp (bits σ src) = 0 <;>
    simp [hE, hF, FVal.isNaN, FVal.isInf] at hn hi ⊢
  · intro h1 h2
    rw [h1] at hn; rw [h2] at hi
    by_cases hE : expField sp (bits σ src) = sp.maxExp
    · by_cases hF : fracField sp (bits σ src) = 0 <;>
      simp [hE, hF, FVal.isNaN, FVal.isInf] at hn hi
    · have hdsel : (if expField sp (bits σ src) = sp.maxExp then
          (if fracField sp (bits σ src) = 0 then FVal.inf (signField (bits σ src)) else FVal.nan)
          else FVal.fin (signField (bits σ src)) (if expField sp (bits σ src) = 0
            then fracField sp (bits σ src) else (2 ^ sp.f + fracField sp (bits σ src)) *
              2 ^ (expField sp (bits σ src) - 1))) =
          FVal.fin (signField (bits σ src)) (if expField sp (bits σ src) = 0
            then fracField sp (bits σ src) else (2 ^ sp.f + fracField sp (bits σ src)) *
              2 ^ (expField sp (bits σ src) - 1)) := by
        rw [ite_neg' hE]
      rw [hdsel, hs]
      refine ⟨_, rfl, ?_⟩
      by_cases h0 : expField sp (bits σ src) = 0
      · rw [ite_pos' h0]
        have hev' : toInt σ u.exponent = 1 - (sp.bias : Int) := by rw [hev, ite_pos' h0]
        have hfv' : toNat σ u.fraction = fracField sp (bits σ src) := by
          rw [hfv]; simp [h0]
        rw [hev', hfv']
        simp
      · rw [ite_neg' h0]
        have hp : 0 < 2 ^ sp.f := Nat.two_pow_pos _
        have hev' : toInt σ u.exponent = (expField sp (bits σ src) : Int) - sp.bias := by
          rw [hev, ite_neg' h0, ite_neg' hE]
        have hfv' : toNat σ u.fraction = fracField sp (bits σ src) + 2 ^ sp.f := by
          rw [hfv]; simp [h0, hE]
        have h1' : 1 ≤ expField sp (bits σ src) := by omega
        have e1 : (toInt σ u.exponent - (1 - (sp.bias : Int))).toNat =
            expField sp (bits σ src) - 1 := by rw [hev']; omega
        rw [e1, hfv']
        refine ⟨?_, by rw [hev']; omega, fun _ => by omega⟩
        push_cast
        rw [Int.add_comm]

/-- The exact sum of two finite operands in the units of the smallest
subnormal, as `addExact` has it. -/
def addFinQ (sp : FSpec) (rm : RM) (s t : Bool) (N1 N2 : Nat) : XVal :=
  let v := FVal.signedMag s N1 + FVal.signedMag t N2
  if v = 0 then .fin (addZeroSign rm s t) 0 sp.qmin else .fin (decide (v < 0)) v.natAbs sp.qmin

theorem addSub_bridge (rm : RM) (s1 t : Bool) (F1 F2 N1 N2 : Nat) (E1 E2 : Int)
    (hN1 : (N1 : Int) = (F1 : Int) * 2 ^ (E1 - (1 - (sp.bias : Int))).toNat)
    (hN2 : (N2 : Int) = (F2 : Int) * 2 ^ (E2 - (1 - (sp.bias : Int))).toNat)
    (hE1 : 1 - (sp.bias : Int) ≤ E1) (hE2 : 1 - (sp.bias : Int) ≤ E2) :
    roundValCpp sp rm (addFinX sp rm s1 t F1 F2 E1 E2) = roundValCpp sp rm (addFinQ sp rm s1 t N1 N2) := by
  unfold addFinX addFinQ
  simp only []
  have hk1 : (E1 - (1 - (sp.bias : Int))).toNat = (E1 - min E1 E2).toNat + (min E1 E2 - (1 - (sp.bias : Int))).toNat := by
    omega
  have hk2 : (E2 - (1 - (sp.bias : Int))).toNat = (E2 - min E1 E2).toNat + (min E1 E2 - (1 - (sp.bias : Int))).toNat := by
    omega
  have hkv : ((min E1 E2 - (1 - (sp.bias : Int))).toNat : Int) = min E1 E2 - (1 - (sp.bias : Int)) := by omega
  generalize (min E1 E2 - (1 - (sp.bias : Int))).toNat = k at hk1 hk2 hkv
  have hK : (0 : Int) < 2 ^ k := by exact_mod_cast Nat.two_pow_pos k
  have hv : FVal.signedMag s1 N1 + FVal.signedMag t N2 =
      (FVal.signedMag s1 F1 * 2 ^ (E1 - min E1 E2).toNat +
        FVal.signedMag t F2 * 2 ^ (E2 - min E1 E2).toNat) * 2 ^ k := by
    unfold FVal.signedMag
    rw [hk1] at hN1; rw [hk2] at hN2
    rw [Int.pow_add] at hN1 hN2
    cases s1 <;> cases t <;> simp [hN1, hN2, Int.mul_assoc, Int.add_mul, Int.neg_mul] 
  generalize FVal.signedMag s1 F1 * 2 ^ (E1 - min E1 E2).toNat +
        FVal.signedMag t F2 * 2 ^ (E2 - min E1 E2).toNat = S at hv ⊢
  rw [hv]
  by_cases hS : S = 0
  · simp only [hS, Int.zero_mul, ite_true]
    rw [roundValCpp_zero, roundValCpp_zero]
  · have hS' : S * 2 ^ k ≠ 0 := by
      intro h
      rcases Int.mul_eq_zero.mp h with h | h
      · exact hS h
      · omega
    rw [ite_neg' hS, ite_neg' hS']
    have hsg : decide (S * 2 ^ k < 0) = decide (S < 0) := by
      by_cases h : S < 0
      · have := Int.mul_neg_of_neg_of_pos h hK; simp [h, this]
      · have := Int.mul_nonneg (Int.not_lt.mp h) (Int.le_of_lt hK)
        simp [h]; omega
    have hab : (S * 2 ^ k).natAbs = S.natAbs * 2 ^ k := by
      rw [Int.natAbs_mul]; simp
    rw [hsg, hab]
    have hq : sp.qmin = min E1 E2 - sp.f - (k : Int) := by
      unfold FSpec.qmin; omega
    rw [hq]
    exact (roundValCpp_scale sp rm _ S.natAbs k (min E1 E2 - sp.f)).symm

/-- The second operand of `add_sub` after the sign flip for a subtraction. -/
def addSubOp2 (subtract : Bool) (u : UFloat) : UFloat :=
  if subtract then { u with sign := u.sign.not } else u

theorem addSubOp2_props (subtract : Bool) (u : UFloat) (σ : Asg) :
    (addSubOp2 subtract u).NaN = u.NaN ∧ (addSubOp2 subtract u).infinity = u.infinity ∧
    (addSubOp2 subtract u).fraction = u.fraction ∧ (addSubOp2 subtract u).exponent = u.exponent ∧
    (addSubOp2 subtract u).sign.eval σ = xor subtract (u.sign.eval σ) := by
  cases subtract <;> simp [addSubOp2, Lit.eval_not]

theorem addSub_decode_eq (rm : RM) (subtract : Bool) {σ : Asg} {src1 src2 : Bv} {u1 u2 : UFloat}
    (hU1 : UnpackSpec sp σ src1 u1) (hU2 : UnpackSpec sp σ src2 u2) :
    roundValCpp sp rm (uAddX sp rm σ u1 (addSubOp2 subtract u2)) =
      addSubSpec sp rm subtract (decodeBv sp σ src1) (decodeBv sp σ src2) := by
  obtain ⟨hnn1, hii1, hff1⟩ := unpack_cases sp hU1
  obtain ⟨hnn2, hii2, hff2⟩ := unpack_cases sp hU2
  obtain ⟨pn, pi, pf, pe, ps⟩ := addSubOp2_props subtract u2 σ
  unfold addSubSpec
  unfold uAddX
  rw [pn, pi, pf, pe, ps]
  by_cases a1 : u1.NaN.eval σ = true
  · simp only [a1, Bool.true_or, ite_true]
    rw [hnn1 a1]; rfl
  · have a1' : u1.NaN.eval σ = false := by simpa using a1
    by_cases b1 : u1.infinity.eval σ = true
    · rw [hii1 a1' b1]
      by_cases a2 : u2.NaN.eval σ = true
      · rw [hnn2 a2]; simp [a1', a2, FVal.flip, addExact]
      · have a2' : u2.NaN.eval σ = false := by simpa using a2
        by_cases b2 : u2.infinity.eval σ = true
        · rw [hii2 a2' b2]
          cases subtract <;> cases h1 : u1.sign.eval σ <;> cases h2 : u2.sign.eval σ <;>
            simp [a1', a2', b1, b2, addExact, FVal.flip, roundValCpp, roundValWith]
        · have b2' : u2.infinity.eval σ = false := by simpa using b2
          obtain ⟨N2, hy, -⟩ := hff2 a2' b2'
          rw [hy]
          cases subtract <;> simp [a1', a2', b1, b2', addExact, FVal.flip, roundValCpp, roundValWith]
    · have b1' : u1.infinity.eval σ = false := by simpa using b1
      obtain ⟨N1, hx, hN1, hE1, hh1⟩ := hff1 a1' b1'
      rw [hx]
      by_cases a2 : u2.NaN.eval σ = true
      · rw [hnn2 a2]; simp [a1', a2, FVal.flip, addExact]
      · have a2' : u2.NaN.eval σ = false := by simpa using a2
        by_cases b2 : u2.infinity.eval σ = true
        · rw [hii2 a2' b2]
          cases subtract <;> simp [a1', a2', b1', b2, addExact, FVal.flip, roundValCpp, roundValWith]
        · have b2' : u2.infinity.eval σ = false := by simpa using b2
          obtain ⟨N2, hy, hN2, hE2, hh2⟩ := hff2 a2' b2'
          rw [hy]
          simp only [a1', a2', b1', b2', Bool.or_self, Bool.false_eq_true, ite_false]
          have hyy : (if subtract then FVal.flip (FVal.fin (u2.sign.eval σ) N2)
              else FVal.fin (u2.sign.eval σ) N2) = FVal.fin (xor subtract (u2.sign.eval σ)) N2 := by
            cases subtract <;> simp [FVal.flip]
          rw [hyy]
          exact addSub_bridge sp rm (u1.sign.eval σ) (xor subtract (u2.sign.eval σ))
            (toNat σ u1.fraction) (toNat σ u2.fraction) N1 N2 (toInt σ u1.exponent)
            (toInt σ u2.exponent) hN1 hN2 hE1 hE2

end Floatbv
