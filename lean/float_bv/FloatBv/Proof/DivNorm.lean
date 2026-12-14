/-
Module: the normalized dividend of `float_bvt::div`

`div` shifts the leading zeros out of the dividend's fraction
(`normalization_shift`) after extending its exponent to
`float_div_exponent_width` bits.  This module says what comes out: the
fraction has `f + 1` bits and is the dividend fraction shifted up until its
top bit is set, and the exponent is the dividend's exponent minus the
shift distance, with the room the extension gave it.
-/

import FloatBv.Proof.Mul
import FloatBv.Impl.Div

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

/-- The dividend after `normalization_shift`. -/
def divNorm (x : BV) : BV × BV :=
  normalizationShift (unpack sp x).fraction
    ((unpack sp x).exponent.resize true (floatDivExponentWidth sp))

theorem div_pow_ge (sp : FSpec) :
    16 ≤ 2 ^ floatDivExponentWidth sp ∧ 4 * sp.f ≤ 2 ^ floatDivExponentWidth sp ∧
    4 * 2 ^ sp.e ≤ 2 ^ floatDivExponentWidth sp := by
  have h1 := addressBits_spec sp.f
  have h2 : 2 ^ (floatDivExponentWidth sp) ≥ 2 ^ (sp.e + 2) :=
    Nat.pow_le_pow_right (by decide) (by unfold floatDivExponentWidth; omega)
  have h3 : 2 ^ (floatDivExponentWidth sp) ≥ 2 ^ (addressBits sp.f + 2) :=
    Nat.pow_le_pow_right (by decide) (by unfold floatDivExponentWidth; omega)
  have e1 : 2 ^ (sp.e + 2) = 4 * 2 ^ sp.e := by rw [Nat.pow_add]; omega
  have e2 : 2 ^ (addressBits sp.f + 2) = 4 * 2 ^ addressBits sp.f := by rw [Nat.pow_add]; omega
  have h4 : 4 ≤ 2 ^ sp.e := by
    have := sp.he
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ sp.e := Nat.pow_le_pow_right (by decide) this
  refine ⟨by omega, by omega, by omega⟩

theorem div_norm_spec (x : BV) :
    (divNorm sp x).1.w = sp.f + 1 ∧ (divNorm sp x).1.Wf ∧ (divNorm sp x).2.Wf ∧
    floatDivExponentWidth sp + 1 ≤ (divNorm sp x).2.w ∧
    ((unpack sp x).fraction.v = 0 → (divNorm sp x).1.v = 0) ∧
    ((unpack sp x).fraction.v ≠ 0 →
      ∃ t : Nat, t ≤ sp.f ∧ 2 ^ sp.f ≤ (unpack sp x).fraction.v * 2 ^ t ∧
        (divNorm sp x).1.v = (unpack sp x).fraction.v * 2 ^ t ∧
        (divNorm sp x).2.toInt = (unpack sp x).exponent.toInt - (t : Int)) := by
  have hw := unpack_widths sp x
  have hF := mul_unpack_fin_lt sp x
  have hewf := unpack_exponent_wf sp x
  have hdp := div_pow_ge sp
  have hhe := sp.he
  have hhf := sp.hf
  have hW : sp.e ≤ floatDivExponentWidth sp := by unfold floatDivExponentWidth; omega
  have hW2 : 2 ≤ floatDivExponentWidth sp := by unfold floatDivExponentWidth; omega
  obtain ⟨r1, r2, r3⟩ := resize_toInt (unpack sp x).exponent (floatDivExponentWidth sp)
    (by omega) (by omega) hewf
  have hfwf : (unpack sp x).fraction.Wf := by unfold BV.Wf; rw [hw.1]; exact hF
  have hn := normalizationShift_spec (unpack sp x).fraction
    ((unpack sp x).exponent.resize true (floatDivExponentWidth sp)) (by omega) hfwf (by omega) r3
  simp only [r2, hw.1] at hn
  obtain ⟨n1, n2, nz, nfin⟩ := hn
  have hext : floatDivExponentWidth sp + 1 ≤ (divNorm sp x).2.w := by
    unfold divNorm; rw [n2]; exact Nat.le_max_right _ _
  have hn2wf : (divNorm sp x).2.Wf := sub_wf _ _
  have hF1 : (unpack sp x).fraction.v ≠ 0 →
      ∃ t : Nat, t ≤ sp.f ∧ 2 ^ sp.f ≤ (unpack sp x).fraction.v * 2 ^ t ∧
        (unpack sp x).fraction.v * 2 ^ t < 2 ^ (sp.f + 1) ∧
        (divNorm sp x).1 = ⟨sp.f + 1, (unpack sp x).fraction.v * 2 ^ t⟩ ∧
        (divNorm sp x).2.toInt = (unpack sp x).exponent.toInt - (t : Int) := by
    intro hne
    have hlo : 2 ^ (Nat.log2 (unpack sp x).fraction.v) ≤ (unpack sp x).fraction.v :=
      Nat.log2_self_le hne
    have hhi : (unpack sp x).fraction.v < 2 ^ (Nat.log2 (unpack sp x).fraction.v + 1) :=
      Nat.lt_log2_self
    have hbn : Nat.log2 (unpack sp x).fraction.v + 1 ≤ sp.f + 1 := by
      have := (Nat.log2_lt hne).mpr hF
      omega
    have hfit : -(2 ^ (max (addressBits (sp.f + 1)) (floatDivExponentWidth sp + 1) - 1) : Int) ≤
        (unpack sp x).exponent.toInt - ((sp.f + 1 - (Nat.log2 (unpack sp x).fraction.v + 1) : Nat) : Int) := by
      have hr := toInt_range (sp.e - 1) (unpack sp x).exponent (by rw [hw.2]; have := sp.he; omega) hewf
      have hm : 2 ^ floatDivExponentWidth sp ≤
          2 ^ (max (addressBits (sp.f + 1)) (floatDivExponentWidth sp + 1) - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hm' : (2 : Int) ^ floatDivExponentWidth sp ≤
          2 ^ (max (addressBits (sp.f + 1)) (floatDivExponentWidth sp + 1) - 1) := by exact_mod_cast hm
      have he : (2 : Int) ^ sp.e = 2 * 2 ^ (sp.e - 1) := by
        have := sp.he
        obtain ⟨k, hk⟩ : ∃ k, sp.e = k + 1 := ⟨sp.e - 1, by omega⟩
        rw [hk, Int.pow_succ]; simp only [Nat.add_sub_cancel]; omega
      have hd1 : (4 : Int) * 2 ^ sp.e ≤ 2 ^ floatDivExponentWidth sp := by exact_mod_cast hdp.2.2
      have hd2 : (4 : Int) * sp.f ≤ 2 ^ floatDivExponentWidth sp := by exact_mod_cast hdp.2.1
      omega
    obtain ⟨c1, c2⟩ := nfin (Nat.log2 (unpack sp x).fraction.v + 1) (by omega) hbn (by simpa using hlo)
      hhi (by
        have e : (unpack sp x).exponent.toInt = ((unpack sp x).exponent.resize true
          (floatDivExponentWidth sp)).toInt := r1.symm
        rw [← e]; exact hfit)
    refine ⟨sp.f + 1 - (Nat.log2 (unpack sp x).fraction.v + 1), by omega, ?_, ?_, c1, ?_⟩
    · have : 2 ^ (Nat.log2 (unpack sp x).fraction.v) * 2 ^ (sp.f + 1 - (Nat.log2 (unpack sp x).fraction.v + 1))
          = 2 ^ sp.f := by rw [← Nat.pow_add]; congr 1; omega
      rw [← this]
      exact Nat.mul_le_mul_right _ hlo
    · have : 2 ^ (Nat.log2 (unpack sp x).fraction.v + 1) * 2 ^ (sp.f + 1 - (Nat.log2 (unpack sp x).fraction.v + 1))
          = 2 ^ (sp.f + 1) := by rw [← Nat.pow_add]; congr 1; omega
      rw [← this]
      exact Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
    · unfold divNorm; rw [c2, r1]
  have hw1 : (divNorm sp x).1.w = sp.f + 1 := n1
  have hwf1 : (divNorm sp x).1.Wf := by
    by_cases hz : (unpack sp x).fraction.v = 0
    · have := nz hz
      unfold BV.Wf; rw [hw1]; show (divNorm sp x).1.v < _
      have h0 : (divNorm sp x).1.v = 0 := this
      rw [h0]; exact Nat.two_pow_pos _
    · obtain ⟨t, ht, -, hb, h1, -⟩ := hF1 hz
      unfold BV.Wf; rw [hw1]; rw [h1]; exact hb
  refine ⟨hw1, hwf1, hn2wf, hext, fun hz => nz hz, fun hne => ?_⟩
  obtain ⟨t, ht, h1, -, h2, h3⟩ := hF1 hne
  exact ⟨t, ht, h1, by rw [h2], h3⟩

end FloatBv
