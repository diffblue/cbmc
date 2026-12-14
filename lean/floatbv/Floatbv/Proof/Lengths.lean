/-
Module: Widths of the results of the rounder's stages

The widths of the vectors the stages of `round_and_pack` return depend only
on the widths of their inputs.  The theorems about the stages need them as
hypotheses of the next stage, so they are proved here, without the `propt`.
-/

import Floatbv.Proof.Pack

namespace Floatbv

open Flattening

variable (P : PropIface)

theorem incrementer_length : ∀ (a : Bv) (c : Lit) (s : P.St),
    (incrementer P a c s).1.1.length = a.length
  | [], c, s => rfl
  | x :: xs, c, s => by
    simp only [incrementer, List.length_cons]
    rw [incrementer_length xs]

theorem landAll_length (c : Lit) : ∀ (bv : Bv) (s : P.St), (landAll P c bv s).1.length = bv.length
  | [], s => rfl
  | x :: xs, s => by
    simp only [landAll, List.length_cons]
    rw [landAll_length c xs]

theorem lorAll_length (c : Lit) : ∀ (bv : Bv) (s : P.St), (lorAll P c bv s).1.length = bv.length
  | [], s => rfl
  | x :: xs, s => by
    simp only [lorAll, List.length_cons]
    rw [lorAll_length c xs]

theorem normalizationShift_length (fr ex : Bv) (s : P.St) (hfr : fr ≠ []) :
    (normalizationShift P fr ex s).1.1.length = fr.length ∧
    (normalizationShift P fr ex s).1.2.length = max (addressBits fr.length) (ex.length + 1) := by
  have hn1 : 1 ≤ fr.length := by
    cases fr with
    | nil => exact absurd rfl hfr
    | cons _ _ => simp
  have hle := addressBits_le fr.length hn1
  have hpos := addressBits_pos fr.length
  unfold normalizationShift
  simp only []
  rw [ite_neg' (show ¬ (fr.length < 2 ^ (addressBits fr.length - 1)) by omega)]
  have hL : (signExt ex (max (addressBits fr.length) (ex.length + 1))).length =
      max (addressBits fr.length) (ex.length + 1) :=
    length_extension _ _ _ (by omega)
  refine ⟨(normStages_length P _ fr s).1, ?_⟩
  simp only [sub]
  rw [addSub_length P _ _ _ _ ?_, hL]
  have hlens := normStages_length P (addressBits fr.length) fr s
  simp only [List.length_append, List.length_reverse, hlens.2, zeros, List.length_replicate, hL]
  omega

theorem pad_length (sp : FSpec) (fr : Bv) :
    (if fr.length < sp.f + 3 then concatenate (zeros (sp.f + 3 - fr.length)) fr else fr).length =
      max fr.length (sp.f + 3) := by
  by_cases h : fr.length < sp.f + 3
  · rw [ite_pos' h]; simp [concatenate, zeros]; omega
  · rw [ite_neg' h, Nat.max_eq_left (by omega)]

theorem denormalizationShift_length (sp : FSpec) (fr ex : Bv) (s : P.St) :
    (denormalizationShift P sp fr ex s).1.1.length = max fr.length (sp.f + 3) ∧
    (denormalizationShift P sp fr ex s).1.2.length = ex.length + 1 := by
  unfold denormalizationShift
  simp only [signExt]
  have hL : (extension ex (ex.length + 1) .signed).length = ex.length + 1 :=
    length_extension _ _ _ (by omega)
  have hpl := pad_length sp fr
  refine ⟨?_, ?_⟩
  · rw [select_length P _ _ _ _ (by
      simp only [List.length_cons, List.length_tail, stickyRightShift_length, hpl]; omega)]
    simp only [List.length_cons, List.length_tail, stickyRightShift_length, hpl]
    omega
  · rw [select_length P _ _ _ _ (by rw [length_buildConstant]), length_buildConstant, hL]

/-- `round_fraction`, when the fraction has more than `f + 1` bits. -/
theorem roundFraction_length (sp : FSpec) (mb : ModeBits) (u : UFloat) (s : P.St)
    (hlen : sp.f + 2 ≤ u.fraction.length) :
    (roundFraction P sp mb u s).1.fraction.length = sp.f + 1 ∧
    (roundFraction P sp mb u s).1.exponent.length = u.exponent.length := by
  unfold roundFraction
  simp only []
  rw [ite_neg' (show ¬ (u.fraction.length < sp.f + 1) by omega),
    ite_neg' (show ¬ (u.fraction.length = sp.f + 1) by omega)]
  simp only [incrementer_length, List.length_append, List.length_dropLast, List.length_singleton,
    extract, List.length_drop, List.length_take]
  exact ⟨by omega, trivial⟩

theorem roundExponent_length (sp : FSpec) (mb : ModeBits) (u : UFloat) (s : P.St)
    (hLe : sp.e < u.exponent.length) :
    (roundExponent P sp mb u s).1.exponent.length = sp.e ∧
    (roundExponent P sp mb u s).1.fraction.length = u.fraction.length := by
  unfold roundExponent
  simp only []
  rw [ite_neg' (show ¬ (u.exponent.length = sp.e) by omega)]
  refine ⟨?_, ?_⟩
  · rw [select_length P _ _ _ _ (by simp only [length_buildConstant, List.length_take]; omega),
      length_buildConstant]
  · rw [select_length P _ _ _ _ (by simp [inverted, zeros])]
    simp [inverted, zeros]

theorem bias_length (sp : FSpec) (u : UFloat) (s : P.St) (hex : u.exponent.length = sp.e)
    (hfr : u.fraction.length = sp.f + 1) :
    (bias P sp u s).1.exponent.length = sp.e ∧ (bias P sp u s).1.fraction.length = sp.f := by
  unfold bias addBias add
  simp only [landAll_length, List.length_take]
  refine ⟨?_, by omega⟩
  rw [addSub_length P _ _ _ _ (by rw [length_buildConstant, hex]), hex]

end Floatbv
