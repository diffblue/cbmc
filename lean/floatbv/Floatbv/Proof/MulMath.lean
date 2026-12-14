/-
Module: The arithmetic behind `mul` and `div`

Equal exact values round equally (`roundValCpp_exeq`), however they are
written as a natural number and an exponent; the exact value of a product
of two unpacked floats is the exact product of the values they denote
(`mul_roundVal`).  No circuits here.
-/

import Floatbv.Spec.Mul
import Floatbv.Proof.RoundAndPack

namespace Floatbv

open Flattening

/-- `M * 2^X = M' * 2^X'`: both are `M * 2^a` and `M' * 2^b` times `2^m`. -/
def ExEq (M : Nat) (X : Int) (M' : Nat) (X' : Int) : Prop :=
  ∃ (m : Int) (a b : Nat), X = m + a ∧ X' = m + b ∧ M * 2 ^ a = M' * 2 ^ b

theorem ExEq.mul {M1 M2 N1 N2 : Nat} {X1 X2 Y1 Y2 : Int} (h1 : ExEq M1 X1 N1 Y1)
    (h2 : ExEq M2 X2 N2 Y2) : ExEq (M1 * M2) (X1 + X2) (N1 * N2) (Y1 + Y2) := by
  obtain ⟨m1, a1, b1, hx1, hy1, hm1⟩ := h1
  obtain ⟨m2, a2, b2, hx2, hy2, hm2⟩ := h2
  refine ⟨m1 + m2, a1 + a2, b1 + b2, by omega, by omega, ?_⟩
  rw [Nat.pow_add, Nat.pow_add]
  calc M1 * M2 * (2 ^ a1 * 2 ^ a2) = (M1 * 2 ^ a1) * (M2 * 2 ^ a2) := by
        rw [Nat.mul_mul_mul_comm]
    _ = (N1 * 2 ^ b1) * (N2 * 2 ^ b2) := by rw [hm1, hm2]
    _ = N1 * N2 * (2 ^ b1 * 2 ^ b2) := by rw [Nat.mul_mul_mul_comm]

/-- Equal exact values round equally. -/
theorem roundValCpp_exeq (sp : FSpec) (rm : RM) (s : Bool) {M M' : Nat} {X X' : Int}
    (h : ExEq M X M' X') :
    roundValCpp sp rm (XVal.fin s M X) = roundValCpp sp rm (XVal.fin s M' X') := by
  obtain ⟨m, a, b, hx, hy, hm⟩ := h
  have e1 : roundValCpp sp rm (XVal.fin s (M * 2 ^ a) m) = roundValCpp sp rm (XVal.fin s M X) := by
    have := roundValCpp_scale sp rm s M a X
    rw [show X - (a : Int) = m by omega] at this
    exact this
  have e2 : roundValCpp sp rm (XVal.fin s (M' * 2 ^ b) m) = roundValCpp sp rm (XVal.fin s M' X') := by
    have := roundValCpp_scale sp rm s M' b X'
    rw [show X' - (b : Int) = m by omega] at this
    exact this
  rw [← e1, ← e2, hm]

/-- `Same` for finite values is `ExEq`. -/
theorem same_fin_exeq {s t : Bool} {M M' : Nat} {X X' : Int}
    (h : XVal.Same (.fin s M X) (.fin t M' X')) : s = t ∧ ExEq M X M' X' := by
  obtain ⟨hs, hm⟩ := h
  refine ⟨hs, min X X', (X - min X X').toNat, (X' - min X X').toNat, by omega, by omega, ?_⟩
  exact_mod_cast hm

/-- Equal-valued finite exact values (same sign, `Same`) round equally. -/
theorem roundValCpp_same_fin (sp : FSpec) (rm : RM) {s t : Bool} {M M' : Nat} {X X' : Int}
    (h : XVal.Same (.fin s M X) (.fin t M' X')) :
    roundValCpp sp rm (XVal.fin s M X) = roundValCpp sp rm (XVal.fin t M' X') := by
  obtain ⟨hs, he⟩ := same_fin_exeq h
  subst hs
  exact roundValCpp_exeq sp rm s he

theorem ufVal_nan (σ : Asg) (u : UFloat) (h : u.NaN.eval σ = true) : ufVal σ u = .nan := by
  unfold ufVal; simp [h]

theorem ufVal_inf (σ : Asg) (u : UFloat) (hn : u.NaN.eval σ = false)
    (h : u.infinity.eval σ = true) : ufVal σ u = .inf (u.sign.eval σ) := by
  unfold ufVal; simp [hn, h]

/-- What the unpacked operand of a finite pattern is: the exact value of the
float, in the form `ufVal` has. -/
theorem same_toX_fin (σ : Asg) (u : UFloat) (s : Bool) (N : Nat) (sp : FSpec)
    (hn : u.NaN.eval σ = false) (hi : u.infinity.eval σ = false)
    (h : XVal.Same (ufVal σ u) ((FVal.fin s N).toX sp)) :
    u.sign.eval σ = s ∧ ExEq (toNat σ u.fraction)
      (toInt σ u.exponent - ((u.fraction.length : Int) - 1)) N sp.qmin := by
  rw [ufVal_fin σ u hn hi] at h
  exact same_fin_exeq h

/-- The product of two unpacked floats, rounded, is the rounding of the
exact product of the values they denote. -/
theorem mul_roundVal (sp : FSpec) (rm : RM) (σ : Asg) (a b : FVal) (u1 u2 u : UFloat)
    (hs1 : XVal.Same (ufVal σ u1) (a.toX sp)) (hs2 : XVal.Same (ufVal σ u2) (b.toX sp))
    (hn1 : u1.NaN.eval σ = a.isNaN) (hi1 : u1.infinity.eval σ = a.isInf)
    (hz1 : u1.zero.eval σ = a.isZero)
    (hn2 : u2.NaN.eval σ = b.isNaN) (hi2 : u2.infinity.eval σ = b.isInf)
    (hz2 : u2.zero.eval σ = b.isZero)
    (hun : u.NaN.eval σ = (a.isNaN || (b.isNaN || ((u1.zero.eval σ && u2.infinity.eval σ) ||
      (u2.zero.eval σ && u1.infinity.eval σ)))))
    (hui : u.infinity.eval σ = (u1.infinity.eval σ || u2.infinity.eval σ))
    (hus : u.sign.eval σ = xor (u1.sign.eval σ) (u2.sign.eval σ))
    (hfr : toNat σ u.fraction = toNat σ u1.fraction * toNat σ u2.fraction)
    (hex : toInt σ u.exponent = toInt σ u1.exponent + toInt σ u2.exponent + 1)
    (hl1 : u1.fraction.length = sp.f + 1) (hl2 : u2.fraction.length = sp.f + 1)
    (hl : u.fraction.length = 2 * (sp.f + 1)) :
    roundValCpp sp rm (ufVal σ u) = roundValCpp sp rm (xMul (a.toX sp) (b.toX sp)) := by
  cases a with
  | nan =>
    have : u.NaN.eval σ = true := by rw [hun]; simp [FVal.isNaN]
    rw [ufVal_nan σ u this]; rfl
  | inf s =>
    cases b with
    | nan =>
      have : u.NaN.eval σ = true := by rw [hun]; simp [FVal.isNaN]
      rw [ufVal_nan σ u this]; rfl
    | inf t =>
      have h1 : u1.infinity.eval σ = true := by rw [hi1]; rfl
      have h2 : u2.infinity.eval σ = true := by rw [hi2]; rfl
      have hz1' : u1.zero.eval σ = false := by rw [hz1]; rfl
      have hz2' : u2.zero.eval σ = false := by rw [hz2]; rfl
      have hnn : u.NaN.eval σ = false := by rw [hun]; simp [FVal.isNaN, hz1', hz2']
      have hii : u.infinity.eval σ = true := by rw [hui, h1]; rfl
      have e1 : ufVal σ u1 = .inf (u1.sign.eval σ) :=
        ufVal_inf σ u1 (by rw [hn1]; rfl) h1
      have e2 : ufVal σ u2 = .inf (u2.sign.eval σ) :=
        ufVal_inf σ u2 (by rw [hn2]; rfl) h2
      rw [e1] at hs1; rw [e2] at hs2
      simp only [FVal.toX, XVal.Same] at hs1 hs2
      rw [ufVal_inf σ u hnn hii, hus, hs1, hs2]; rfl
    | fin t N =>
      by_cases hN : N = 0
      · subst hN
        have hz2' : u2.zero.eval σ = true := by rw [hz2]; rfl
        have h1 : u1.infinity.eval σ = true := by rw [hi1]; rfl
        have : u.NaN.eval σ = true := by rw [hun]; simp [hz2', h1]
        rw [ufVal_nan σ u this]; simp [FVal.toX, xMul]
      · have hz2' : u2.zero.eval σ = false := by
          rw [hz2]; cases N with
          | zero => exact absurd rfl hN
          | succ n => rfl
        have hz1' : u1.zero.eval σ = false := by rw [hz1]; rfl
        have h1 : u1.infinity.eval σ = true := by rw [hi1]; rfl
        have h2 : u2.infinity.eval σ = false := by rw [hi2]; rfl
        have hnn : u.NaN.eval σ = false := by
          rw [hun]; simp [FVal.isNaN, hz1', hz2', h2]
        have hii : u.infinity.eval σ = true := by rw [hui, h1]; rfl
        have e1 : ufVal σ u1 = .inf (u1.sign.eval σ) :=
          ufVal_inf σ u1 (by rw [hn1]; rfl) h1
        rw [e1] at hs1
        simp only [FVal.toX, XVal.Same] at hs1
        have hs2' := (same_toX_fin σ u2 t N sp (by rw [hn2]; rfl) h2 hs2).1
        rw [ufVal_inf σ u hnn hii, hus, hs1, hs2']
        simp [FVal.toX, xMul, hN]
  | fin s N =>
    cases b with
    | nan =>
      have : u.NaN.eval σ = true := by rw [hun]; simp [FVal.isNaN]
      rw [ufVal_nan σ u this]; rfl
    | inf t =>
      by_cases hN : N = 0
      · subst hN
        have hz1' : u1.zero.eval σ = true := by rw [hz1]; rfl
        have h2 : u2.infinity.eval σ = true := by rw [hi2]; rfl
        have : u.NaN.eval σ = true := by rw [hun]; simp [hz1', h2]
        rw [ufVal_nan σ u this]; simp [FVal.toX, xMul]
      · have hz1' : u1.zero.eval σ = false := by
          rw [hz1]; cases N with
          | zero => exact absurd rfl hN
          | succ n => rfl
        have hz2' : u2.zero.eval σ = false := by rw [hz2]; rfl
        have h2 : u2.infinity.eval σ = true := by rw [hi2]; rfl
        have h1 : u1.infinity.eval σ = false := by rw [hi1]; rfl
        have hnn : u.NaN.eval σ = false := by
          rw [hun]; simp [FVal.isNaN, hz1', hz2', h1]
        have hii : u.infinity.eval σ = true := by rw [hui, h2]; simp
        have e2 : ufVal σ u2 = .inf (u2.sign.eval σ) :=
          ufVal_inf σ u2 (by rw [hn2]; rfl) h2
        rw [e2] at hs2
        simp only [FVal.toX, XVal.Same] at hs2
        have hs1' := (same_toX_fin σ u1 s N sp (by rw [hn1]; rfl) h1 hs1).1
        rw [ufVal_inf σ u hnn hii, hus, hs1', hs2]
        simp [FVal.toX, xMul, hN]
    | fin t N' =>
      have hz1' : u1.infinity.eval σ = false := by rw [hi1]; rfl
      have hz2' : u2.infinity.eval σ = false := by rw [hi2]; rfl
      have hnn : u.NaN.eval σ = false := by
        rw [hun]; simp [FVal.isNaN, hz1', hz2']
      have hii : u.infinity.eval σ = false := by rw [hui, hz1', hz2']; rfl
      obtain ⟨hs1', he1⟩ := same_toX_fin σ u1 s N sp (by rw [hn1]; rfl) hz1' hs1
      obtain ⟨hs2', he2⟩ := same_toX_fin σ u2 t N' sp (by rw [hn2]; rfl) hz2' hs2
      rw [ufVal_fin σ u hnn hii, hus, hs1', hs2']
      simp only [FVal.toX, xMul]
      apply roundValCpp_exeq
      rw [hl1] at he1
      rw [hl2] at he2
      obtain ⟨m, a, b, hx, hy, hm⟩ := ExEq.mul he1 he2
      refine ⟨m, a, b, ?_, ?_, by rw [hfr]; exact hm⟩
      · rw [hex, hl]; omega
      · omega
