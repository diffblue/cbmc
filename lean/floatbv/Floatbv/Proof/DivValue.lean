/-
Module: The value of an unpacked quotient

`div_roundVal`: if the unpacked float `u` that `div` hands to the rounder
has the flags, sign, fraction and exponent the circuit computes, rounding its
exact value gives `divSpec` of the decoded operands.  No circuits here.
-/

import Floatbv.Proof.DivMath

namespace Floatbv

open Flattening

theorem roundValCpp_zero (sp : FSpec) (rm : RM) (s : Bool) (X : Int) :
    roundValCpp sp rm (XVal.fin s 0 X) = FVal.fin s 0 := by
  rw [roundValCpp_fin]
  have : roundMag sp rm s 0 X = 0 := by simp [roundMag]
  rw [this]
  simp

theorem same_toX_inf (σ : Asg) (u : UFloat) (t : Bool) (sp : FSpec)
    (hn : u.NaN.eval σ = false) (hi : u.infinity.eval σ = true)
    (h : XVal.Same (ufVal σ u) ((FVal.inf t).toX sp)) : u.sign.eval σ = t := by
  rw [ufVal_inf σ u hn hi] at h
  exact h

theorem ExEq.eq_zero {M M' : Nat} {X X' : Int} (h : ExEq M X M' X') (hM : M' = 0) : M = 0 := by
  obtain ⟨m, a, b, _, _, hm⟩ := h
  rw [hM, Nat.zero_mul] at hm
  have := Nat.two_pow_pos a
  rcases Nat.eq_zero_or_pos M with h | h
  · exact h
  · have := Nat.mul_pos h this; omega

theorem div_roundVal (sp : FSpec) (rm : RM) (σ : Asg) (a b : FVal) (u1 u2 u : UFloat) (δ : Nat)
    (hs1 : XVal.Same (ufVal σ u1) (a.toX sp)) (hs2 : XVal.Same (ufVal σ u2) (b.toX sp))
    (hn1 : u1.NaN.eval σ = a.isNaN) (hi1 : u1.infinity.eval σ = a.isInf)
    (hz1 : u1.zero.eval σ = a.isZero)
    (hn2 : u2.NaN.eval σ = b.isNaN) (hi2 : u2.infinity.eval σ = b.isInf)
    (hz2 : u2.zero.eval σ = b.isZero)
    (hun : u.NaN.eval σ = (u1.NaN.eval σ || (u2.NaN.eval σ ||
      ((u1.zero.eval σ && u2.zero.eval σ) || (u1.infinity.eval σ && u2.infinity.eval σ)))))
    (hui : u.infinity.eval σ = (((!u1.zero.eval σ) && ((!u1.NaN.eval σ) && u2.zero.eval σ)) ||
      (u1.infinity.eval σ && ((!u2.NaN.eval σ) && (!u2.zero.eval σ)))))
    (hus : u.sign.eval σ = xor (u1.sign.eval σ) (u2.sign.eval σ))
    (hfz : u1.NaN.eval σ = false → u2.infinity.eval σ = true → toNat σ u.fraction = 0)
    (hfq : toNat σ u2.fraction ≠ 0 → ¬ (u1.NaN.eval σ = false ∧ u2.infinity.eval σ = true) →
      toNat σ u.fraction =
        2 * (toNat σ u1.fraction * 2 ^ δ * 2 ^ (sp.f + 2) / toNat σ u2.fraction) +
          (if toNat σ u1.fraction * 2 ^ δ * 2 ^ (sp.f + 2) % toNat σ u2.fraction = 0
            then 0 else 1))
    (htop : toNat σ u1.fraction ≠ 0 → 2 ^ sp.f ≤ toNat σ u1.fraction * 2 ^ δ)
    (hex : toNat σ u1.fraction ≠ 0 →
      toInt σ u.exponent = toInt σ u1.exponent - δ - toInt σ u2.exponent + sp.f)
    (hl1 : u1.fraction.length = sp.f + 1) (hl2 : u2.fraction.length = sp.f + 1)
    (hl : u.fraction.length = 2 * (sp.f + 1) + 2) :
    roundValCpp sp rm (ufVal σ u) = divSpec sp rm a b := by
  cases a with
  | nan =>
    have : u.NaN.eval σ = true := by rw [hun, hn1]; simp [FVal.isNaN]
    rw [ufVal_nan σ u this]; rfl
  | inf s =>
    cases b with
    | nan =>
      have : u.NaN.eval σ = true := by rw [hun, hn2]; simp [FVal.isNaN]
      rw [ufVal_nan σ u this]; rfl
    | inf t =>
      have : u.NaN.eval σ = true := by rw [hun, hi1, hi2]; simp [FVal.isInf]
      rw [ufVal_nan σ u this]; rfl
    | fin t N =>
      have hnn1 : u1.NaN.eval σ = false := by rw [hn1]; rfl
      have hnn2 : u2.NaN.eval σ = false := by rw [hn2]; rfl
      have hz1' : u1.zero.eval σ = false := by rw [hz1]; rfl
      have hi1' : u1.infinity.eval σ = true := by rw [hi1]; rfl
      have hi2' : u2.infinity.eval σ = false := by rw [hi2]; rfl
      have hnn : u.NaN.eval σ = false := by rw [hun]; simp [hnn1, hnn2, hz1', hi2']
      have hii : u.infinity.eval σ = true := by
        rw [hui]; simp only [hz1', hnn1, hi1', hnn2]
        cases u2.zero.eval σ <;> simp
      have e1 : ufVal σ u1 = .inf (u1.sign.eval σ) := ufVal_inf σ u1 hnn1 hi1'
      rw [e1] at hs1
      simp only [FVal.toX, XVal.Same] at hs1
      have hs2' := (same_toX_fin σ u2 t N sp hnn2 hi2' hs2).1
      rw [ufVal_inf σ u hnn hii, hus, hs1, hs2']
      rfl
  | fin s N1 =>
    cases b with
    | nan =>
      have : u.NaN.eval σ = true := by rw [hun, hn2]; simp [FVal.isNaN]
      rw [ufVal_nan σ u this]; rfl
    | inf t =>
      have hnn1 : u1.NaN.eval σ = false := by rw [hn1]; rfl
      have hnn2 : u2.NaN.eval σ = false := by rw [hn2]; rfl
      have hz2' : u2.zero.eval σ = false := by rw [hz2]; rfl
      have hi1' : u1.infinity.eval σ = false := by rw [hi1]; rfl
      have hi2' : u2.infinity.eval σ = true := by rw [hi2]; rfl
      have hnn : u.NaN.eval σ = false := by rw [hun]; simp [hnn1, hnn2, hz2', hi1']
      have hii : u.infinity.eval σ = false := by rw [hui]; simp [hz2', hi1']
      have hs1' := (same_toX_fin σ u1 s N1 sp hnn1 hi1' hs1).1
      have hs2' := (same_toX_inf σ u2 t sp hnn2 hi2' hs2)
      rw [ufVal_fin σ u hnn hii, hus, hs1', hs2', hfz hnn1 hi2', hl]
      exact roundValCpp_zero sp rm _ _
    | fin t N2 =>
      have hnn1 : u1.NaN.eval σ = false := by rw [hn1]; rfl
      have hnn2 : u2.NaN.eval σ = false := by rw [hn2]; rfl
      have hi1' : u1.infinity.eval σ = false := by rw [hi1]; rfl
      have hi2' : u2.infinity.eval σ = false := by rw [hi2]; rfl
      have hs1' := (same_toX_fin σ u1 s N1 sp hnn1 hi1' hs1)
      have hs2' := (same_toX_fin σ u2 t N2 sp hnn2 hi2' hs2)
      by_cases hN2 : N2 = 0
      · subst hN2
        have hz2' : u2.zero.eval σ = true := by rw [hz2]; rfl
        by_cases hN1 : N1 = 0
        · subst hN1
          have hz1' : u1.zero.eval σ = true := by rw [hz1]; rfl
          have : u.NaN.eval σ = true := by rw [hun]; simp [hz1', hz2']
          rw [ufVal_nan σ u this]; simp [divSpec]; rfl
        · have hz1' : u1.zero.eval σ = false := by
            rw [hz1]; cases N1 with
            | zero => exact absurd rfl hN1
            | succ n => rfl
          have hnn : u.NaN.eval σ = false := by rw [hun]; simp [hnn1, hnn2, hz1', hi1', hi2']
          have hii : u.infinity.eval σ = true := by rw [hui]; simp [hz1', hnn1, hz2']
          rw [ufVal_inf σ u hnn hii, hus, hs1'.1, hs2'.1]
          simp [divSpec, hN1]; rfl
      · have hz2' : u2.zero.eval σ = false := by
          rw [hz2]; cases N2 with
          | zero => exact absurd rfl hN2
          | succ n => rfl
        have hnn : u.NaN.eval σ = false := by
          rw [hun]; cases u1.zero.eval σ <;> simp [hnn1, hnn2, hz2', hi2']
        have hii : u.infinity.eval σ = false := by rw [hui]; simp [hz2', hi1']
        rw [ufVal_fin σ u hnn hii, hus, hs1'.1, hs2'.1]
        by_cases hN1 : N1 = 0
        · have hF1 : toNat σ u1.fraction = 0 := hs1'.2.eq_zero hN1
          have hF2ne : toNat σ u2.fraction ≠ 0 := hs2'.2.ne_zero hN2
          have hM := hfq hF2ne (by intro ⟨_, h⟩; rw [hi2'] at h; exact absurd h (by simp))
          rw [hF1, Nat.zero_mul, Nat.zero_mul, Nat.zero_div, Nat.zero_mod] at hM
          simp only [Nat.mul_zero, ite_true, Nat.add_zero] at hM
          rw [hM, roundValCpp_zero]
          simp [divSpec, hN2, hN1]
        · have hF1ne : toNat σ u1.fraction ≠ 0 := hs1'.2.ne_zero hN1
          have hF2ne : toNat σ u2.fraction ≠ 0 := hs2'.2.ne_zero hN2
          have hM := hfq hF2ne (by intro ⟨_, h⟩; rw [hi2'] at h; exact absurd h (by simp))
          have hexp := hex hF1ne
          have e1 : toInt σ u1.exponent - ((u1.fraction.length : Int) - 1) =
              toInt σ u1.exponent - sp.f := by rw [hl1]; push_cast; omega
          have e2 : toInt σ u2.exponent - ((u2.fraction.length : Int) - 1) =
              toInt σ u2.exponent - sp.f := by rw [hl2]; push_cast; omega
          have h1 := hs1'.2
          have h2 := hs2'.2
          rw [e1] at h1
          rw [e2] at h2
          have hF2lt := toNat_lt σ u2.fraction
          rw [hl2] at hF2lt
          have := div_value_fin sp rm (xor s t) N1 N2 (toNat σ u1.fraction) (toNat σ u2.fraction) δ
            (toNat σ u.fraction) (toInt σ u1.exponent) (toInt σ u2.exponent)
            (toInt σ u.exponent - ((u.fraction.length : Int) - 1)) hN1 hN2 h1 h2
            (htop hF1ne) hF2lt hM (by rw [hexp, hl]; push_cast; omega)
          rw [this]
          simp [divSpec, hN2, hN1]

end Floatbv
