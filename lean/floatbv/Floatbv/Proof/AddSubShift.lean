/-
Module: `add_sub`, the shift stage

`addSub_shift_enc`: the larger operand is padded by three zero bits and
extended by two at the top (`8 * F`); the smaller is padded likewise, shifted
right by the limited distance, the lost bits are ORed into bit 0, and it is
extended (`addSubShift (8 * F) dist`, `Proof/AddSubMath.lean`).
-/

import Floatbv.Proof.AddSubAlign
import Floatbv.Proof.AddSubMath

namespace Floatbv

open Flattening

variable (P : PropIface)

theorem addSub_toNat_pad (σ : Asg) (nf : Bv) :
    toNat σ (concatenate (zeros 3) nf) = 8 * toNat σ nf := by
  rw [toNat_concatenate, toNat_zeros]
  simp [zeros]

theorem addSub_toNat_head (σ : Asg) (h : Lit) (t : Bv) :
    toNat σ (h :: t) = (h.eval σ).toNat + 2 * toNat σ t := rfl

/-- The shift stage. -/
theorem addSub_shift_enc (sp : FSpec) {s : P.St} {nf1 nf2 lim : Bv}
    (h1 : HasBelow.below (P.next s) nf1) (h2 : HasBelow.below (P.next s) nf2)
    (hl : HasBelow.below (P.next s) lim)
    (hf1 : nf1.length = sp.f + 1) (hf2 : nf2.length = sp.f + 1)
    (hlim : lim.length ≤ sizeTBits) :
    Encodes P s (addSubShiftStage P nf1 nf2 lim s) (fun _ => True)
      (fun σ r => r.1.length = sp.f + 6 ∧ toNat σ r.1 = 8 * toNat σ nf1 ∧
        r.2.length = sp.f + 6 ∧ toNat σ r.2 = addSubShift (8 * toNat σ nf2) (toNat σ lim)) := by
  unfold addSubShiftStage
  simp only []
  have hp2 : HasBelow.below (P.next s) (concatenate (zeros 3) nf2) :=
    Bv.below_append.mpr ⟨below_zeros _ _, h2⟩
  have hp2l : (concatenate (zeros 3) nf2).length = sp.f + 4 := by
    simp [concatenate, zeros, hf2]; try omega
  refine Encodes.bind (stickyRightShift_enc P hlim hp2 hl) fun l1 b1 => ?_
  have hshl : ∀ st, (stickyRightShift P (concatenate (zeros 3) nf2) lim st).1.1.length = sp.f + 4 :=
    fun st => by rw [stickyRightShift_length, hp2l]
  refine Encodes.bind (P.lor_enc (below_headD b1.1) b1.2) fun l2 b2 => ?_
  have hb1 := Bv.below_mono l2 b1.1
  refine Encodes.pure ⟨?_, ?_⟩ ?_
  · exact below_extension (Bv.below_append.mpr ⟨below_zeros _ _, Bv.below_mono (by omega) h1⟩) _ _
  · refine below_extension (HasBelow.list_cons.mpr ⟨b2, fun l hl => ?_⟩) _ _
    exact hb1 l (List.mem_of_mem_tail hl)
  intro σ hor ⟨hlen, hv, hs⟩
  clear l1 l2 b1 b2 hb1 hshl
  have hp1l : (concatenate (zeros 3) nf1).length = sp.f + 4 := by
    simp [concatenate, zeros, hf1]; try omega
  generalize stickyRightShift P (concatenate (zeros 3) nf2) lim s = R at *
  obtain ⟨⟨sh, stk⟩, st⟩ := R
  simp only [] at *
  generalize P.lor (sh.headD (Lit.const false)) stk st = hh at *
  obtain ⟨x, t, rfl⟩ : ∃ x t, sh = x :: t := by
    cases sh with
    | nil => simp at hlen; omega
    | cons x t => exact ⟨x, t, rfl⟩
  simp only [List.headD_cons, List.tail_cons] at *
  have hf2l : (hh.1 :: t).length = sp.f + 4 := by
    simp at hlen ⊢; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (zeroExt (concatenate (zeros 3) nf1) ((concatenate (zeros 3) nf1).length + 2)).length
      = (concatenate (zeros 3) nf1).length + 2 from length_extension _ _ _ (by omega)]
    omega
  · unfold zeroExt
    rw [toNat_zeroExtension σ _ _ (by omega), addSub_toNat_pad]
  · rw [show (zeroExt (hh.1 :: t) ((hh.1 :: t).length + 2)).length
      = (hh.1 :: t).length + 2 from length_extension _ _ _ (by omega)]
    omega
  · unfold zeroExt
    rw [toNat_zeroExtension σ _ _ (by omega), addSub_toNat_head]
    rw [addSub_toNat_head] at hv
    rw [addSub_toNat_pad] at hv hs
    unfold addSubShift
    generalize 8 * toNat σ nf2 = y at *
    generalize y / 2 ^ toNat σ lim = q at *
    generalize y % 2 ^ toNat σ lim = r at *
    have hvq : (Lit.eval σ x).toNat + 2 * toNat σ t = q := hv
    by_cases hr : r = 0 <;> by_cases hq : q % 2 = 0 <;>
    rcases Bool.eq_false_or_eq_true (x.eval σ) with hx | hx <;>
    rcases Bool.eq_false_or_eq_true (stk.eval σ) with hk | hk <;>
    simp [hx, hk, hr, hq] at hor hs hvq ⊢ <;> simp [hor] <;> omega

end Floatbv
