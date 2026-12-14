/-
Module: `mul` is IEEE multiplication

`mul_enc`: for operands that are patterns of the format, the result of
`float_utilst::mul` decodes to the rounding (`roundValCpp`, G1 included) of
the exact product of the values the operands denote (`mulSpec`): NaN
propagates, `0 * inf` is NaN, an infinity times a non-zero is an infinity of
the XOR of the signs, and the sign of a zero product is the XOR as well.

The preconditions beyond the mode literals (B3): the fraction of the format
is shorter than `2^e` bits (`f < 2^e`; true of every IEEE interchange
format), so that the exponent of the double-width product fits the exponent
width the rounder works with, and the shift distances fit `std::size_t`
(assumption B4, `max e (address_bits f) + 4 ≤ 64`).
-/

import Floatbv.Proof.MulCircuit
import Floatbv.Proof.MulLength

namespace Floatbv

open Flattening

variable (P : PropIface)

/-- `bv_utils.inc`. -/
theorem muldiv_inc_enc {s : P.St} {a : Bv} (ha : HasBelow.below (P.next s) a) :
    Encodes P s (inc P a s) (fun _ => True)
      (fun σ r => r.length = a.length ∧ toNat σ r = (toNat σ a + 1) % 2 ^ a.length) := by
  unfold inc
  have h := incrementer_enc P a (Lit.const true) s ha trivial
  refine h.post h.below.1 ?_
  intro σ _ ⟨hl, hv⟩
  refine ⟨hl, ?_⟩
  simp only [Lit.eval_const, Bool.toNat_true] at hv
  have hlt := toNat_lt σ a
  have hlt' : toNat σ ((incrementer P a (Lit.const true) s).1.1) < 2 ^ a.length := by
    have := toNat_lt σ ((incrementer P a (Lit.const true) s).1.1)
    rwa [hl] at this
  generalize toNat σ ((incrementer P a (Lit.const true) s).1.1) = x at *
  generalize ((incrementer P a (Lit.const true) s).1.2.eval σ) = c at *
  generalize toNat σ a = y at *
  generalize 2 ^ a.length = N at *
  cases c
  · simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hv
    rw [← hv]; exact (Nat.mod_eq_of_lt (by omega)).symm
  · simp only [Bool.toNat_true, Nat.mul_one] at hv
    have : y + 1 = N + x := by omega
    rw [this, Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hlt']

theorem mul_ab (f : Nat) (hf : 1 ≤ f) : addressBits (2 * (f + 1)) ≤ addressBits f + 2 := by
  have h1 := addressBits_le (2 * (f + 1)) (by omega)
  have h2 := addressBits_ge f
  have h3 := addressBits_pos f
  by_cases hc : addressBits f + 2 < addressBits (2 * (f + 1))
  · exfalso
    have h4 : 2 ^ (addressBits f + 2) ≤ 2 ^ (addressBits (2 * (f + 1)) - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h5 : 2 ^ (addressBits f + 2) = 4 * 2 ^ addressBits f := by
      rw [Nat.pow_add]; omega
    have h6 : 2 ^ 1 ≤ 2 ^ addressBits f := Nat.pow_le_pow_right (by decide) h3
    omega
  · omega

theorem mul_sizeOK (sp : FSpec) (u : UFloat) (hfl : u.fraction.length = 2 * (sp.f + 1))
    (hel : u.exponent.length = sp.e + 2) (hB4 : max sp.e (addressBits sp.f) + 4 ≤ sizeTBits) :
    SizeOK sp u := by
  unfold SizeOK
  rw [hfl, hel]
  have := mul_ab sp.f sp.hf
  omega

theorem mul_expWide (sp : FSpec) (σ : Asg) (u : UFloat) (hfl : u.fraction.length = 2 * (sp.f + 1))
    (hel : u.exponent.length = sp.e + 2) (hlo : -(2 : Int) ^ sp.e + 1 ≤ toInt σ u.exponent)
    (hfe : sp.f < 2 ^ sp.e) : ExpWide sp u σ := by
  unfold ExpWide
  rw [hfl, hel]
  have h1 : sp.e + 2 ≤ max (addressBits (2 * (sp.f + 1)))
      (max (sp.e + 2) (max (addressBits sp.f) sp.e + 1) + 1) - 1 := by omega
  have h2 : (2 : Int) ^ (sp.e + 2) ≤ 2 ^ (max (addressBits (2 * (sp.f + 1)))
      (max (sp.e + 2) (max (addressBits sp.f) sp.e + 1) + 1) - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) h1
  have h3 : (2 : Int) ^ (sp.e + 2) = 4 * 2 ^ sp.e := by
    rw [Int.pow_add]; omega
  have h4 : (sp.f : Int) < 2 ^ sp.e := by exact_mod_cast hfe
  push_cast
  omega

/-- The exponent arithmetic of `mul` does not wrap: two exponents of `e` bits
and `+ 1` fit `e + 2` bits. -/
theorem mul_exp_range (σ : Asg) (e1 e2 : Bv) (n : Nat) (hn : 1 ≤ n) (h1 : e1.length = n)
    (h2 : e2.length = n) (hne1 : e1 ≠ []) (hne2 : e2 ≠ []) :
    -(2 : Int) ^ n + 1 ≤ toInt σ e1 + toInt σ e2 + 1 ∧
      toInt σ e1 + toInt σ e2 + 1 ≤ (2 : Int) ^ n - 1 := by
  have r1 := toInt_range σ e1 hne1
  have r2 := toInt_range σ e2 hne2
  rw [h1] at r1; rw [h2] at r2
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have : (2 : Int) ^ (k + 1) = 2 * 2 ^ k := by rw [Int.pow_succ]; omega
  simp only [Nat.add_sub_cancel] at r1 r2
  omega

theorem mul_frac_val (σ : Asg) (F1 F2 fr1 fr2 pr : Bv) (n : Nat) (hl1 : F1.length = n)
    (hl2 : F2.length = n) (hf1 : fr1.length = n * 2) (hv1 : toNat σ fr1 = toNat σ F1)
    (hv2 : toNat σ fr2 = toNat σ F2) (hm : MulRel σ fr1 fr2 pr) :
    toNat σ pr = toNat σ F1 * toNat σ F2 := by
  obtain ⟨_, hv⟩ := hm
  rw [hv, hv1, hv2, hf1]
  apply Nat.mod_eq_of_lt
  have a1 := toNat_lt σ F1
  have a2 := toNat_lt σ F2
  rw [hl1] at a1; rw [hl2] at a2
  calc toNat σ F1 * toNat σ F2 < 2 ^ n * 2 ^ n := Nat.mul_lt_mul'' a1 a2
    _ = 2 ^ (n * 2) := by rw [← Nat.pow_add]; congr 1; omega

theorem mul_exp_val (σ : Asg) (e1 e2 x1 x2 ad ex : Bv) (n : Nat) (hn : 2 ≤ n)
    (he1 : e1.length = n) (he2 : e2.length = n) (hx1 : x1.length = n + 2)
    (hx2 : x2.length = n + 2) (hx1v : toInt σ x1 = toInt σ e1) (hx2v : toInt σ x2 = toInt σ e2)
    (hadd : AddSubRel σ x1 x2 false ad) (hinc : ex.length = ad.length ∧
      toNat σ ex = (toNat σ ad + 1) % 2 ^ ad.length) :
    toInt σ ex = toInt σ e1 + toInt σ e2 + 1 := by
  have hne1 : e1 ≠ [] := by intro h; rw [h] at he1; simp at he1; omega
  have hne2 : e2 ≠ [] := by intro h; rw [h] at he2; simp at he2; omega
  have hxne : x1 ≠ [] := by intro h; rw [h] at hx1; simp at hx1
  have hadl : ad.length = n + 2 := by rw [hadd.1, hx1]
  have hrng := mul_exp_range σ e1 e2 n (by omega) he1 he2 hne1 hne2
  have hpow : (2 : Int) ^ n ≤ (2 : Int) ^ (n + 2 - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
  have hsum := muldiv_toInt_add σ hxne (by rw [hx1, hx2]) hadd
    (by rw [hx1, hx1v, hx2v]; omega)
    (by rw [hx1, hx1v, hx2v]; omega)
  rw [hx1v, hx2v] at hsum
  have hexne : ex ≠ [] := by
    intro h; rw [h, hadl] at hinc; simp at hinc
  have hadm := toInt_emod σ ad
  refine toInt_eq_of_emod σ ex _ hexne (by rw [hinc.1, hadl]; omega)
    (by rw [hinc.1, hadl]; omega) ?_
  rw [hinc.2, hinc.1]
  push_cast
  rw [← hadm, ← hsum, Int.add_emod (toInt σ ad % _) 1, Int.emod_emod, ← Int.add_emod]

theorem mulBody_enc (sp : FSpec) {s : P.St} {mb : ModeBits} {src1 src2 : Bv} {u1 u2 : UFloat}
    (hmb : mb.Below (P.next s)) (hw1 : WF sp src1) (hw2 : WF sp src2)
    (hb1 : HasBelow.below (P.next s) src1) (hb2 : HasBelow.below (P.next s) src2)
    (hu1 : HasBelow.below (P.next s) u1) (hu2 : HasBelow.below (P.next s) u2)
    (hfl1 : u1.fraction.length = sp.f + 1) (hfl2 : u2.fraction.length = sp.f + 1)
    (hel1 : u1.exponent.length = sp.e) (hel2 : u2.exponent.length = sp.e)
    (hfe : sp.f < 2 ^ sp.e) (hB4 : max sp.e (addressBits sp.f) + 4 ≤ sizeTBits) :
    Encodes P s (mulBody P sp mb src1 src2 u1 u2 s) (fun _ => True)
      (fun σ r => UnpackSpec sp σ src1 u1 → UnpackSpec sp σ src2 u2 →
        r.length = sp.width ∧ ∀ rm, mb.Denotes σ rm →
          decodeBv sp σ r = mulSpec sp rm (decodeBv sp σ src1) (decodeBv sp σ src2)) := by
  unfold mulBody
  dsimp only
  have hf1 : (zeroExt u1.fraction (u1.fraction.length * 2)).length = (sp.f + 1) * 2 := by
    rw [zeroExt, length_extension _ _ _ (by omega), hfl1]
  have hf2 : (zeroExt u2.fraction (u2.fraction.length * 2)).length = (sp.f + 1) * 2 := by
    rw [zeroExt, length_extension _ _ _ (by omega), hfl2]
  have hz1 : HasBelow.below (P.next s) (zeroExt u1.fraction (u1.fraction.length * 2)) :=
    below_extension hu1.2.2.2.2.1 _ _
  have hz2 : HasBelow.below (P.next s) (zeroExt u2.fraction (u2.fraction.length * 2)) :=
    below_extension hu2.2.2.2.2.1 _ _
  have hmul := muldiv_unsignedMultiplier_length P _ (zeroExt u1.fraction (u1.fraction.length * 2))
    (zeroExt u2.fraction (u2.fraction.length * 2)) s rfl (by rw [hf1, hf2])
  rw [hf1] at hmul
  refine Encodes.bind (unsignedMultiplier_enc P _ _ _ s rfl (by rw [hf1, hf2]) hz1 hz2)
    fun l1 b1 => ?_
  have hne1 : u1.exponent ≠ [] := by
    intro h; rw [h] at hel1; have := sp.he; simp at hel1; omega
  have hne2 : u2.exponent ≠ [] := by
    intro h; rw [h] at hel2; have := sp.he; simp at hel2; omega
  have hx1 : HasBelow.below (P.next s) (signExt u1.exponent (u1.exponent.length + 2)) :=
    below_extension hu1.2.2.2.2.2 _ _
  have hx2 : HasBelow.below (P.next s) (signExt u2.exponent (u2.exponent.length + 2)) :=
    below_extension hu2.2.2.2.2.2 _ _
  have hxl1 : (signExt u1.exponent (u1.exponent.length + 2)).length = sp.e + 2 := by
    rw [signExt, length_extension _ _ _ (by omega), hel1]
  have hxl2 : (signExt u2.exponent (u2.exponent.length + 2)).length = sp.e + 2 := by
    rw [signExt, length_extension _ _ _ (by omega), hel2]
  refine Encodes.bind (addSub_enc P false (a := signExt u1.exponent (u1.exponent.length + 2))
    (b := signExt u2.exponent (u2.exponent.length + 2)) (by rw [hxl1, hxl2])
    (HasBelow.mono l1 hx1) (HasBelow.mono l1 hx2)) fun l2 b2 => ?_
  have hadl : ∀ s', (add P (signExt u1.exponent (u1.exponent.length + 2))
      (signExt u2.exponent (u2.exponent.length + 2)) s').1.length = sp.e + 2 := fun s' => by
    rw [add, addSub_length P _ _ _ _ (by rw [hxl1, hxl2]), hxl1]
  have hinl : ∀ (a : Bv) s', (inc P a s').1.length = a.length := fun a s' => by
    unfold inc; exact incrementer_length P a _ s'
  refine Encodes.bind (muldiv_inc_enc P b2) fun l3 b3 => ?_
  refine Encodes.bind (P.lxor_enc (Lit.Below.mono (by omega) hu1.1)
    (Lit.Below.mono (by omega) hu2.1)) fun l4 b4 => ?_
  refine Encodes.bind (P.lor_enc (Lit.Below.mono (by omega) hu1.2.1)
    (Lit.Below.mono (by omega) hu2.2.1)) fun l5 b5 => ?_
  refine Encodes.bind (fIsNaN_enc P sp hw1 (HasBelow.mono (by omega) hb1)) fun l6 b6 => ?_
  refine Encodes.bind (fIsNaN_enc P sp hw2 (HasBelow.mono (by omega) hb2)) fun l7 b7 => ?_
  refine Encodes.bind (P.land_enc (Lit.Below.mono (by omega) hu1.2.2.1)
    (Lit.Below.mono (by omega) hu2.2.1)) fun l8 b8 => ?_
  refine Encodes.bind (P.land_enc (Lit.Below.mono (by omega) hu2.2.2.1)
    (Lit.Below.mono (by omega) hu1.2.1)) fun l9 b9 => ?_
  refine Encodes.bind (muldiv_lorL4_enc P (Lit.Below.mono (by omega) b6)
    (Lit.Below.mono (by omega) b7) (Lit.Below.mono (by omega) b8) b9) fun l10 b10 => ?_
  refine (muldiv_rap_enc P sp (mb := mb) (ModeBits.Below.mono (by omega) hmb) ?_ ?_ ?_ ?_).mono ?_
  · exact ⟨Lit.Below.mono (by omega) b4, Lit.Below.mono (by omega) b5, trivial,
      b10, HasBelow.mono (by omega) b1, HasBelow.mono (by omega) b3⟩
  · intro h; dsimp only at h; rw [h] at hmul; simp at hmul
  · apply List.ne_nil_of_length_pos
    show 0 < (inc P _ _).1.length
    rw [hinl, hadl]; omega
  · exact mul_sizeOK sp _ (by dsimp only; rw [hmul]; omega)
      (by dsimp only; rw [hinl, hadl]) hB4
  · intro σ _ ⟨hlen, hrap⟩ hnan hc4 hc3 hn2 hn1 hinf hsg hinc hadd hmult U1 U2
    refine ⟨hlen, fun rm hD => ?_⟩
    have hfr := mul_frac_val σ u1.fraction u2.fraction _ _ _ (sp.f + 1) hfl1 hfl2
      (by rw [zeroExt, length_extension _ _ _ (by omega), hfl1])
      (by rw [zeroExt, toNat_zeroExtension _ _ _ (by omega)])
      (by rw [zeroExt, toNat_zeroExtension _ _ _ (by omega)]) hmult
    have hex := mul_exp_val σ u1.exponent u2.exponent _ _ _ _ sp.e sp.he hel1 hel2 hxl1 hxl2
      (toInt_signExt σ _ hne1 _ (by omega))
      (toInt_signExt σ _ hne2 _ (by omega)) hadd hinc
    have hlo : -(2 : Int) ^ sp.e + 1 ≤ toInt σ u1.exponent + toInt σ u2.exponent + 1 :=
      (mul_exp_range σ u1.exponent u2.exponent sp.e (by have := sp.he; omega) hel1 hel2 hne1
        hne2).1
    refine (hrap rm hD (mul_expWide sp σ _ ?_ ?_ ?_ hfe)).trans ?_
    · dsimp only; rw [hmul]; omega
    · dsimp only; rw [hinl, hadl]
    · dsimp only; exact Int.le_trans hlo (Int.le_of_eq hex.symm)
    unfold mulSpec
    refine mul_roundVal sp rm σ _ _ u1 u2 _ U1.value U2.value U1.nan U1.inf U1.zero U2.nan U2.inf
      U2.zero ?_ ?_ ?_ ?_ ?_ hfl1 hfl2 ?_
    · rw [hn1, hn2, hc3, hc4] at hnan; exact hnan
    · dsimp only; exact hinf
    · dsimp only; exact hsg
    · dsimp only; exact hfr
    · dsimp only; exact hex
    · dsimp only; rw [hmul]; omega

/-- `float_utilst::mul` is IEEE multiplication: the result decodes to the
rounding of the exact product of the operands, in the rounding mode the mode
literals denote.  Hypotheses: the operands are patterns of the format and
mention allocated variables, `f < 2^e`, and the shift distances fit
`std::size_t` (`max e (address_bits f) + 4 ≤ 64`). -/
theorem mul_enc (sp : FSpec) {s : P.St} {mb : ModeBits} {src1 src2 : Bv}
    (hmb : mb.Below (P.next s)) (hw1 : WF sp src1) (hw2 : WF sp src2)
    (hb1 : HasBelow.below (P.next s) src1) (hb2 : HasBelow.below (P.next s) src2)
    (hfe : sp.f < 2 ^ sp.e) (hB4 : max sp.e (addressBits sp.f) + 4 ≤ sizeTBits) :
    Encodes P s (mul P sp mb src1 src2 s) (fun _ => True)
      (fun σ r => r.length = sp.width ∧ ∀ rm, mb.Denotes σ rm →
        decodeBv sp σ r = mulSpec sp rm (decodeBv sp σ src1) (decodeBv sp σ src2)) := by
  unfold mul
  dsimp only
  refine Encodes.bind (unpack_enc P sp hw1 hb1) fun l1 b1 => ?_
  refine Encodes.bind (unpack_enc P sp hw2 (HasBelow.mono l1 hb2)) fun l2 b2 => ?_
  refine (mulBody_enc P sp (ModeBits.Below.mono (by omega) hmb) hw1 hw2
    (HasBelow.mono (by omega) hb1) (HasBelow.mono (by omega) hb2) (HasBelow.mono l2 b1) b2
    (unpack_fraction_length P sp hw1 s) (unpack_fraction_length P sp hw2 _)
    (unpack_exponent_length P sp hw1 s) (unpack_exponent_length P sp hw2 _) hfe hB4).mono ?_
  intro σ _ h U2 U1
  exact h U1 U2

/-- Outside round-ties-to-away, `mulSpec` is IEEE 754 rounding of the exact
product (`roundVal`); under ties-to-away the two differ exactly on overflow
(finding G1). -/
theorem mulSpec_eq_roundVal (sp : FSpec) (rm : RM) (h : rm ≠ .away) (a b : FVal) :
    mulSpec sp rm a b = roundVal sp rm (xMul (a.toX sp) (b.toX sp)) :=
  roundValCpp_eq_roundVal sp rm _ h

end Floatbv
