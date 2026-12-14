/-
Module: `div` of `float_bvt` is IEEE division

For operands `x`, `y` of `spec.width()` bits and mode literals that denote
`rm`, `div` returns the pattern that decodes to the IEEE 754 rounding of the
exact quotient of the values `x` and `y` denote, whatever the circuit
computes for the quotient and remainder of a division by zero
(`BV.udiv`, `BV.umod`): NaN operands, `0 / 0` and `inf / inf` give NaN
(§7.2); `x / 0` is an infinity for finite non-zero `x` and for `x = inf`
(§6.1, §7.3); a finite value divided by an infinity is a zero (§6.1); the
sign is the exclusive or of the signs (§6.3); otherwise the exact quotient is
rounded (§4.3), with the overflow behaviour of `roundValC` (finding G1).

The quotient the circuit computes is not exact: it is the quotient of the
padded fractions plus a sticky bit for the remainder.  That the rounding of
this equals the rounding of the exact quotient is `div_core`
(`DivArith.lean`), a statement about numbers; this module applies it.
-/

import FloatBv.Proof.DivFin

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

/-- The result of rounding a finite magnitude: the overflow rule of `round_exponent`. -/
def divFin (rm : RM) (s : Bool) (N : Nat) : FVal :=
  if N ≤ sp.maxN then .fin s N else if otiC rm s then .inf s else .fin s sp.maxN

theorem roundValC_fin_eq (rm : RM) (s : Bool) (M : Nat) (X : Int) :
    roundValC sp rm (.fin s M X) = divFin sp rm s (roundMag sp rm s M X) := rfl

/-- IEEE division of exact values (IEEE 754 §4.3, §6.1, §6.3, §7.2, §7.3), with `fin _ 0 _`
a zero, rounded to the format with the overflow rule of `round_exponent`. -/
def divValC (rm : RM) : XVal → XVal → FVal
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf _, .inf _ => .nan
  | .inf s, .fin t _ _ => .inf (s != t)
  | .fin s _ _, .inf t => .fin (s != t) 0
  | .fin s M X, .fin t M' X' =>
    if M' = 0 then (if M = 0 then .nan else .inf (s != t))
    else if M = 0 then .fin (s != t) 0
    else divFin sp rm (s != t) (divRatMag sp rm (s != t) M M' (X - X'))

theorem divU_NaN (zq zr : Nat) (x y : BV) :
    (divUnpacked sp zq zr x y).NaN =
      ((unpack sp x).NaN || ((unpack sp y).NaN ||
        (((unpack sp x).zero && (unpack sp y).zero) ||
          ((unpack sp x).infinity && (unpack sp y).infinity)))) := rfl

theorem divU_infinity (zq zr : Nat) (x y : BV) :
    (divUnpacked sp zq zr x y).infinity =
      ((!(unpack sp x).zero && (!(unpack sp x).NaN && (unpack sp y).zero)) ||
        ((unpack sp x).infinity && (!(unpack sp y).NaN && !(unpack sp y).zero))) := rfl

theorem divU_sign (zq zr : Nat) (x y : BV) :
    (divUnpacked sp zq zr x y).sign = ((unpack sp x).sign != (unpack sp y).sign) := rfl

theorem div_frac_forced (zq zr : Nat) (x y : BV)
    (h : (!(unpack sp x).NaN && (unpack sp y).infinity) = true) :
    (divUnpacked sp zq zr x y).fraction.v = 0 := by
  rw [divUnpacked_fraction, h]; rfl

theorem div_frac_zero (zq zr : Nat) (x y : BV)
    (hnf : (!(unpack sp x).NaN && (unpack sp y).infinity) = false)
    (hz : (unpack sp x).fraction.v = 0) (hF2 : (unpack sp y).fraction.v ≠ 0) :
    (divUnpacked sp zq zr x y).fraction.v = 0 := by
  obtain ⟨nw, nwf, -, -, nz, -⟩ := div_norm_spec sp x
  have hn1v : (divNorm sp x).1.v < 2 ^ (sp.f + 1) := by rw [← nw]; exact nwf
  have hfs := divFrac_spec sp zq zr (divNorm sp x).1 (unpack sp y).fraction nw hn1v
    (unpack_widths sp y).1
  have := hfs.2.2 hF2
  rw [divUnpacked_fraction, hnf]
  simp only [ite_false, Bool.false_eq_true]
  rw [this, nz hz]
  simp

theorem div_val (zq zr : Nat) (x y : BV) (hx : x.w = sp.width) (hy : y.w = sp.width) (rm : RM) :
    roundValC sp rm (ufVal (divUnpacked sp zq zr x y)) =
      divValC sp rm ((dec sp x).toX sp) ((dec sp y).toX sp) := by
  have hhf := sp.hf
  have fx := mul_unpack_nan sp x hx
  have fy := mul_unpack_nan sp y hy
  have ix := mul_unpack_inf sp x hx
  have iy := mul_unpack_inf sp y hy
  have gx := mul_unpack_fin sp x hx
  have gy := mul_unpack_fin sp y hy
  unfold ufVal
  rw [divU_NaN, divU_infinity, divU_sign]
  cases hdx : dec sp x with
  | nan =>
    have a1 := fx hdx
    simp [a1, FVal.toX, divValC, roundValC]
  | inf s =>
    obtain ⟨a1, a2, a3, a4⟩ := ix s hdx
    cases hdy : dec sp y with
    | nan =>
      have b1 := fy hdy
      simp [b1, FVal.toX, divValC, roundValC]
    | inf t =>
      obtain ⟨b1, b2, b3, b4⟩ := iy t hdy
      simp [a1, a2, a3, b1, b2, b3, FVal.toX, divValC, roundValC]
    | fin t N' =>
      obtain ⟨b1, b2, b3, k, b4, b5, b6, b7, b8⟩ := gy t N' hdy
      by_cases hN' : N' = 0
      · simp [a1, a2, a3, a4, b1, b2, b3, b4, hN', FVal.toX, divValC, roundValC]
      · simp [a1, a2, a3, a4, b1, b2, b3, b4, hN', FVal.toX, divValC, roundValC]
  | fin s N =>
    obtain ⟨a1, a2, a3, k1, a4, a5, a6, a7, a8⟩ := gx s N hdx
    cases hdy : dec sp y with
    | nan =>
      have b1 := fy hdy
      simp [b1, FVal.toX, divValC, roundValC]
    | inf t =>
      obtain ⟨b1, b2, b3, b4⟩ := iy t hdy
      have hfz := div_frac_forced sp zq zr x y (by rw [a1, b2]; rfl)
      simp [a1, a2, a3, b1, b2, b3, a4, b4, hfz, FVal.toX, divValC, roundValC, roundMag]
    | fin t N' =>
      obtain ⟨b1, b2, b3, k2, b4, b5, b6, b7, b8⟩ := gy t N' hdy
      by_cases hN' : N' = 0
      · by_cases hN : N = 0
        · simp [a1, a2, a3, b1, b2, b3, hN', hN, FVal.toX, divValC, roundValC]
        · simp [a1, a2, a3, a4, b1, b2, b3, b4, hN', hN, FVal.toX, divValC, roundValC]
      · by_cases hN : N = 0
        · have hF1 : (unpack sp x).fraction.v = 0 := by
            rw [hN] at a7
            rcases Nat.mul_eq_zero.mp a7.symm with h | h
            · exact h
            · exact absurd h (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
          have hF2 : (unpack sp y).fraction.v ≠ 0 := by
            intro h; rw [h, Nat.zero_mul] at b7; exact hN' b7
          have hfz := div_frac_zero sp zq zr x y (by rw [a1, b2]; rfl) hF1 hF2
          simp [a1, a2, a3, b1, b2, b3, a4, b4, hN', hN, hfz, FVal.toX, divValC, roundValC,
            roundMag]
        · obtain ⟨c1, c2, c3⟩ := div_fin_fin sp zq zr x y hx hy s t N N' hdx hdy hN hN' rm
          have hsg : ((unpack sp x).sign != (unpack sp y).sign) = (s != t) := by rw [a4, b4]
          simp [a1, a2, a3, b1, b2, b3, hN', hN, FVal.toX, divValC]
          rw [hsg, roundValC_fin_eq, c3, Int.sub_self]

/-- Facts about the unbiased float of `div` that hold for all operands. -/
theorem div_unpacked_facts (zq zr : Nat) (x y : BV) :
    (divUnpacked sp zq zr x y).fraction.w = 2 * sp.f + 4 ∧
    (divUnpacked sp zq zr x y).fraction.Wf ∧
    floatDivExponentWidth sp + 1 ≤ (divUnpacked sp zq zr x y).exponent.w ∧
    (divUnpacked sp zq zr x y).exponent.Wf := by
  obtain ⟨nw, nwf, n2wf, hext, -, -⟩ := div_norm_spec sp x
  have hn1v : (divNorm sp x).1.v < 2 ^ (sp.f + 1) := by rw [← nw]; exact nwf
  have hfs := divFrac_spec sp zq zr (divNorm sp x).1 (unpack sp y).fraction nw hn1v
    (unpack_widths sp y).1
  refine ⟨?_, ?_, ?_, divExp_wf sp _ _⟩
  · rw [divUnpacked_fraction]; split
    · exact hfs.1
    · exact hfs.1
  · rw [divUnpacked_fraction]; split
    · show 0 < 2 ^ (divFrac zq zr (divNorm sp x).1 (unpack sp y).fraction).w
      exact Nat.two_pow_pos _
    · unfold BV.Wf; rw [hfs.1]; exact hfs.2.1
  · rw [divUnpacked_exponent, divExp_w]; exact hext

/-- **`div` is IEEE division.**  For operands `x`, `y` of `width` bits and mode
literals `b` that denote `rm`, the result has `width` bits and decodes to the rounding
of the exact quotient (`divValC`), with the overflow behaviour of `roundValC`
(finding G1), for every value `zq`, `zr` the divider circuit may produce for a zero
divisor. -/
theorem div_spec (b : RMBits) (rm : RM) (hb : b.Denotes rm) (zq zr : Nat) (x y : BV)
    (hx : x.w = sp.width) (hy : y.w = sp.width) :
    (div sp b zq zr x y).w = sp.width ∧
    dec sp (div sp b zq zr x y) = divValC sp rm ((dec sp x).toX sp) ((dec sp y).toX sp) := by
  have hhf := sp.hf
  obtain ⟨fw, fwf, ext, ewf⟩ := div_unpacked_facts sp zq zr x y
  have hdp := div_pow_ge sp
  have hr := rounder_spec sp b rm hb (divUnpacked sp zq zr x y) (by omega) fwf
    (by omega) ewf ?_
  · refine ⟨hr.1, ?_⟩
    show dec sp (rounder sp b (divUnpacked sp zq zr x y)) = _
    rw [hr.2]
    exact div_val sp zq zr x y hx hy rm
  · obtain ⟨-, -, hge, hge2⟩ := rounderEx0_spec sp (divUnpacked sp zq zr x y) (by omega) ewf
    have hext : (rounderEx0 sp (divUnpacked sp zq zr x y)).w + 1 ≤
        rounderExt sp (divUnpacked sp zq zr x y) := Nat.le_max_right _ _
    obtain ⟨k, hk⟩ : ∃ k, (divUnpacked sp zq zr x y).exponent.w = k + 1 :=
      ⟨(divUnpacked sp zq zr x y).exponent.w - 1, by omega⟩
    have hr0 := toInt_range k (divUnpacked sp zq zr x y).exponent hk ewf
    have hWk : 2 ^ floatDivExponentWidth sp ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hp : 2 ^ (k + 1) ≤ 2 ^ (rounderExt sp (divUnpacked sp zq zr x y) - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hp' : (2 : Int) ^ (k + 1) ≤ 2 ^ (rounderExt sp (divUnpacked sp zq zr x y) - 1) := by
      exact_mod_cast hp
    have hWk' : (2 : Int) ^ floatDivExponentWidth sp ≤ 2 ^ k := by exact_mod_cast hWk
    have e2 : (2 : Int) ^ (k + 1) = 2 * 2 ^ k := by rw [Int.pow_succ]; omega
    have hd1 : (16 : Int) ≤ 2 ^ floatDivExponentWidth sp := by exact_mod_cast hdp.1
    have hd2 : (4 : Int) * sp.f ≤ 2 ^ floatDivExponentWidth sp := by exact_mod_cast hdp.2.1
    rw [fw]
    omega

end FloatBv
