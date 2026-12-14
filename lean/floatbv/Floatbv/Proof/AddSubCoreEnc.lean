/-
Module: `add_sub` rounds the exact sum (the stages composed)

`addSubCore_enc`: for unpacked operands `u1`, `u2` (the second one with its
sign already flipped for a subtraction) `add_sub` returns the pattern that
`roundValCpp` assigns to the exact sum `uAddX`, in every mode the literals
denote.  The proof composes the `Encodes` theorems of the stages
(`addSub_align_enc`, `addSub_shift_enc`, `addSub_sum_enc`, `addSub_exp_enc`,
`addSub_flags_enc`, `roundAndPack_enc`) and hands their posts to
`addSub_final`.
-/

import Floatbv.Proof.AddSubFinal

namespace Floatbv

open Flattening

variable (P : PropIface)

theorem addSubCore_enc (sp : FSpec) {s : P.St} {mb : ModeBits} {u1 u2 : UFloat}
    (hmb : mb.Below (P.next s)) (hu1 : HasBelow.below (P.next s) u1)
    (hu2 : HasBelow.below (P.next s) u2)
    (hf1 : u1.fraction.length = sp.f + 1) (hf2 : u2.fraction.length = sp.f + 1)
    (he1 : u1.exponent.length = sp.e) (he2 : u2.exponent.length = sp.e)
    (hnb : addressBits (sp.f + 3) ≤ sp.e + 1) (hnb64 : addressBits (sp.f + 3) ≤ sizeTBits)
    (hwide : sp.f + 6 + 2 ^ sp.e ≤ 2 ^ (max (addressBits sp.f) sp.e + 1) + 1)
    (hsz : max (addressBits sp.f) sp.e + 3 ≤ sizeTBits ∧ addressBits (sp.f + 6) + 1 ≤ sizeTBits) :
    Encodes P s (addSubCore P sp mb u1 u2 s) (fun _ => True)
      (fun σ r => r.length = sp.width ∧
        ∀ rm, mb.Denotes σ rm → AddSubFinOK sp σ u1 → AddSubFinOK sp σ u2 →
          AddSubDistOK sp σ u1 u2 →
          decodeBv sp σ r = roundValCpp sp rm (uAddX sp rm σ u1 u2)) := by
  have hal := addSubAlign_length P sp u1 u2 s hf1 hf2 he1 he2 hnb
  unfold addSubCore
  simp only []
  refine Encodes.bind (addSub_align_enc P sp hu1 hu2 hf1 hf2 he1 he2 hnb) fun l1 b1 => ?_
  have hsh := addSubShiftStage_length P sp (addSubAlign P sp u1 u2 s).1.2.2.1
    (addSubAlign P sp u1 u2 s).1.2.2.2.1 (addSubAlign P sp u1 u2 s).1.2.2.2.2
    (addSubAlign P sp u1 u2 s).2 hal.2.1 hal.2.2.1
  refine Encodes.bind (addSub_shift_enc P sp b1.2.2.1 b1.2.2.2.1 b1.2.2.2.2 hal.2.1 hal.2.2.1
    (by rw [hal.2.2.2]; exact hnb64)) fun l2 b2 => ?_
  clear hsh
  generalize addSubAlign P sp u1 u2 s = A at *
  obtain ⟨⟨s2b, be, nf1, nf2, lim⟩, st1⟩ := A
  simp only [] at *
  have hsh := addSubShiftStage_length P sp nf1 nf2 lim st1 hal.2.1 hal.2.2.1
  generalize addSubShiftStage P nf1 nf2 lim st1 = SH at *
  obtain ⟨⟨fr1, fr2⟩, st2⟩ := SH
  simp only [] at *
  refine Encodes.bind (P.lxor_enc (Lit.Below.mono (by omega) hu1.1)
    (Lit.Below.mono (by omega) hu2.1)) fun l3 b3 => ?_
  have hsuml : ∀ c st, (addSubLit P fr1 fr2 c st).1.length = sp.f + 6 := fun c st => by
    rw [addSubLit_length P _ _ _ _ (by rw [hsh.1, hsh.2]), hsh.1]
  refine Encodes.bind (addSub_sum_enc P (sp.f + 6) (by have := sp.hf; omega)
    (Bv.below_mono (by omega) b2.1) (Bv.below_mono (by omega) b2.2) b3 hsh.1 hsh.2)
    fun l4 b4 => ?_
  have hne : ∀ c st, (addSubLit P fr1 fr2 c st).1 ≠ [] := fun c st => by
    intro h; have := hsuml c st; rw [h] at this; simp at this
  refine Encodes.bind (addSub_absoluteValue_enc P (hne _ _) b4) fun l5 b5 => ?_
  have hfrl : ∀ (a : Bv) st, a.length = sp.f + 6 → (absoluteValue P a st).1.length = sp.f + 6 :=
    fun a st h => by rw [addSub_absoluteValue_length, h]
  refine Encodes.bind (addSub_exp_enc P sp.e (by have := sp.he; omega)
    (Bv.below_mono (by omega) b1.2.1) hal.1) fun l6 b6 => ?_
  have hexl : ∀ st, (add P (signExt be (be.length + 1)) (buildConstant 2 (be.length + 1)) st).1.length
      = sp.e + 1 := fun st => by
    unfold add
    have e1 : (signExt be (be.length + 1)).length = sp.e + 1 := by
      unfold signExt; rw [length_extension _ _ _ (by omega)]; omega
    have e2 : (buildConstant 2 (be.length + 1)).length = sp.e + 1 := by
      rw [length_buildConstant]; omega
    rw [addSub_length P _ _ _ _ (by rw [e1, e2]), e1]
  refine Encodes.bind (addSub_flags_enc P mb (ModeBits.Below.mono (by omega) hmb)
    (HasBelow.mono (by omega) hu1) (HasBelow.mono (by omega) hu2) (Lit.Below.mono (by omega) b1.1)
    (Lit.Below.mono (by omega) (below_signBit b4)) (Bv.below_mono (by omega) b5) b6) fun l7 b7 => ?_
  refine (roundAndPack_enc P sp (mb := mb) (ModeBits.Below.mono (by omega) hmb) b7 ?_ ?_ ?_).mono ?_
  · show (absoluteValue P _ _).1 ≠ []
    intro h
    have := congrArg List.length h
    rw [addSub_absoluteValue_length, hsuml] at this
    simp at this
  · show (add P _ _ _).1 ≠ []
    intro h
    have := congrArg List.length h
    rw [hexl] at this
    simp at this
  · show max (addressBits (absoluteValue P _ _).1.length)
      (max (add P _ _ _).1.length (max (addressBits sp.f) sp.e + 1) + 1) + 1 ≤ sizeTBits
    rw [addSub_absoluteValue_length, hsuml, hexl]
    omega
  intro σ _ hR hfl hex habs hsum hlx hsh2 hal2
  exact addSub_final sp σ mb u1 u2 _ _ _ _ _ _ _ _ hf1 hf2 hwide hal2 hsh2 hlx hsum habs hex hfl hR

end Floatbv
