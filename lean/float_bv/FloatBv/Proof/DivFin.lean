/-
Module: `div` of two finite non-zero values

The core of `div_spec`: for operands that unpack to finite non-zero values,
the unbiased float `div` hands to the rounder denotes a value that rounds
(`roundMag`) to the same scaled magnitude as the exact quotient of the operands
(`divRatMag`), by `div_core` and the scaling lemmas of `DivArith.lean`.
-/

import FloatBv.Proof.DivParts
import FloatBv.Proof.DivArith

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

theorem div_fin_fin (zq zr : Nat) (x y : BV) (hx : x.w = sp.width) (hy : y.w = sp.width)
    (s t : Bool) (N N' : Nat) (hdx : dec sp x = .fin s N) (hdy : dec sp y = .fin t N')
    (hN : N ≠ 0) (hN' : N' ≠ 0) (rm : RM) :
    (divUnpacked sp zq zr x y).sign = (s != t) ∧
    (divUnpacked sp zq zr x y).fraction.w = 2 * sp.f + 4 ∧
    roundMag sp rm (s != t) (divUnpacked sp zq zr x y).fraction.v
      ((divUnpacked sp zq zr x y).exponent.toInt -
        (((divUnpacked sp zq zr x y).fraction.w : Int) - 1)) =
      divRatMag sp rm (s != t) N N' (sp.qmin - sp.qmin) := by
  have hhf := sp.hf
  have hhe := sp.he
  obtain ⟨a1, a2, a3, k1, a4, a5, a6, a7, a8⟩ := mul_unpack_fin sp x hx s N hdx
  obtain ⟨b1, b2, b3, k2, b4, b5, b6, b7, b8⟩ := mul_unpack_fin sp y hy t N' hdy
  have hF1 : (unpack sp x).fraction.v ≠ 0 := by
    intro h; rw [h, Nat.zero_mul] at a7; exact hN a7
  have hF2 : (unpack sp y).fraction.v ≠ 0 := by
    intro h; rw [h, Nat.zero_mul] at b7; exact hN' b7
  obtain ⟨nw, nwf, n2wf, hext, -, hnz⟩ := div_norm_spec sp x
  obtain ⟨t', ht', hlo, hn1, hn2⟩ := hnz hF1
  have hn1v : (divNorm sp x).1.v < 2 ^ (sp.f + 1) := by rw [← nw]; exact nwf
  have hfs := divFrac_spec sp zq zr (divNorm sp x).1 (unpack sp y).fraction nw hn1v b5
  have hfalse : (!(unpack sp x).NaN && (unpack sp y).infinity) = false := by
    rw [a1, b2]; rfl
  have hfr : (divUnpacked sp zq zr x y).fraction =
      divFrac zq zr (divNorm sp x).1 (unpack sp y).fraction := by
    rw [divUnpacked_fraction, hfalse]; simp
  have hdp := div_pow_ge sp
  -- the exponent
  have hew1 := unpack_exponent_wf sp x
  have hew2 := unpack_exponent_wf sp y
  have hw1 := (unpack_widths sp x).2
  have hw2 := (unpack_widths sp y).2
  obtain ⟨k, hk⟩ : ∃ k, (divNorm sp x).2.w = k + 1 := ⟨(divNorm sp x).2.w - 1, by omega⟩
  have r1 := toInt_range (sp.e - 1) (unpack sp x).exponent (by rw [hw1]; omega) hew1
  have r2 := toInt_range (sp.e - 1) (unpack sp y).exponent (by rw [hw2]; omega) hew2
  have hpk : 2 ^ floatDivExponentWidth sp ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpk' : (2 : Int) ^ floatDivExponentWidth sp ≤ 2 ^ k := by exact_mod_cast hpk
  have hd1 : (4 : Int) * 2 ^ sp.e ≤ 2 ^ floatDivExponentWidth sp := by exact_mod_cast hdp.2.2
  have hd2 : (4 : Int) * sp.f ≤ 2 ^ floatDivExponentWidth sp := by exact_mod_cast hdp.2.1
  have he : (2 : Int) ^ sp.e = 2 * 2 ^ (sp.e - 1) := by
    obtain ⟨j, hj⟩ : ∃ j, sp.e = j + 1 := ⟨sp.e - 1, by omega⟩
    rw [hj, Int.pow_succ]; simp only [Nat.add_sub_cancel]; omega
  have hf0 : (sp.f : Int) < 2 ^ k := by omega
  have hWe : sp.e ≤ floatDivExponentWidth sp := by unfold floatDivExponentWidth; omega
  have hh2 : (unpack sp y).exponent.w ≤ k + 1 := by rw [hw2]; omega
  have hh2' : 1 ≤ (unpack sp y).exponent.w := by rw [hw2]; omega
  have hex := divExp_toInt sp (divNorm sp x).2 (unpack sp y).exponent k hk
    hh2 hh2' hew2
    (by rw [hn2]; omega) (by rw [hn2]; omega) hf0 (by rw [hn2]; omega) (by rw [hn2]; omega)
  have hexu : (divUnpacked sp zq zr x y).exponent.toInt =
      (unpack sp x).exponent.toInt - (t' : Int) - (unpack sp y).exponent.toInt + sp.f := by
    rw [divUnpacked_exponent, hex, hn2]
  have hfw : (divUnpacked sp zq zr x y).fraction.w = 2 * sp.f + 4 := by
    rw [hfr]; exact hfs.1
  have hsg : (divUnpacked sp zq zr x y).sign = (s != t) := by
    show ((unpack sp x).sign != (unpack sp y).sign) = _
    rw [a4, b4]
  refine ⟨hsg, hfw, ?_⟩
  -- the value
  have hv : (divUnpacked sp zq zr x y).fraction.v =
      2 * ((unpack sp x).fraction.v * 2 ^ t' * 2 ^ (sp.f + 2) / (unpack sp y).fraction.v) +
        (if (unpack sp x).fraction.v * 2 ^ t' * 2 ^ (sp.f + 2) % (unpack sp y).fraction.v = 0
          then 0 else 1) := by
    rw [hfr, hfs.2.2 hF2, hn1]
  have hQ : 2 ^ (sp.f + 1) ≤ (unpack sp x).fraction.v * 2 ^ t' * 2 ^ (sp.f + 2) /
      (unpack sp y).fraction.v := by
    have hpos : 0 < (unpack sp y).fraction.v := Nat.pos_of_ne_zero hF2
    rw [Nat.le_div_iff_mul_le hpos]
    have h1 : 2 ^ (sp.f + 1) * (unpack sp y).fraction.v < 2 ^ (sp.f + 1) * 2 ^ (sp.f + 1) :=
      Nat.mul_lt_mul_of_pos_left b6 (Nat.two_pow_pos _)
    have h2 : 2 ^ sp.f * 2 ^ (sp.f + 2) ≤ (unpack sp x).fraction.v * 2 ^ t' * 2 ^ (sp.f + 2) :=
      Nat.mul_le_mul_right _ hlo
    have h3 : 2 ^ (sp.f + 1) * 2 ^ (sp.f + 1) = 2 ^ sp.f * 2 ^ (sp.f + 2) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    omega
  have hcore := div_core sp rm (s != t) ((unpack sp x).fraction.v * 2 ^ t' * 2 ^ (sp.f + 2))
    (unpack sp y).fraction.v ((unpack sp x).exponent.toInt - (t' : Int) -
      (unpack sp y).exponent.toInt + sp.f - (((2 * sp.f + 4 : Nat) : Int) - 1) + 1)
    (Nat.pos_of_ne_zero hF2) hQ
  rw [hv, hexu, hfw]
  have e1 : (((unpack sp x).exponent.toInt - (t' : Int) - (unpack sp y).exponent.toInt + sp.f) -
      (((2 * sp.f + 4 : Nat) : Int) - 1)) = ((unpack sp x).exponent.toInt - (t' : Int) -
      (unpack sp y).exponent.toInt + sp.f - (((2 * sp.f + 4 : Nat) : Int) - 1) + 1) - 1 := by
    omega
  rw [e1, ← hcore]
  -- both sides are the rounding of the same rational
  have hsc1 := div_ratMag_scale sp rm (s != t) (unpack sp x).fraction.v (unpack sp y).fraction.v
    (t' + (sp.f + 2)) 0 ((unpack sp x).exponent.toInt - (t' : Int) -
      (unpack sp y).exponent.toInt + sp.f - (((2 * sp.f + 4 : Nat) : Int) - 1) + 1)
    (Nat.pos_of_ne_zero hF1) (Nat.pos_of_ne_zero hF2)
  have hsc2 := div_ratMag_scale sp rm (s != t) (unpack sp x).fraction.v (unpack sp y).fraction.v
    k1 k2 (sp.qmin - sp.qmin) (Nat.pos_of_ne_zero hF1) (Nat.pos_of_ne_zero hF2)
  rw [a7, b7, hsc2]
  rw [Nat.pow_add, ← Nat.mul_assoc] at hsc1
  rw [Nat.pow_zero, Nat.mul_one] at hsc1
  rw [hsc1]
  congr 1
  rw [a8, b8]
  push_cast
  omega

end FloatBv
