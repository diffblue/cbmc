/-
Module: `div` is IEEE division

`div_enc`: for operands that are patterns of the format, the result of
`float_utilst::div` decodes to `divSpec` of the values the operands denote
(`Spec/Div.lean`): NaN propagates, `0/0` and `inf/inf` are NaN, `x/0` is an
infinity of the XOR of the signs for finite non-zero `x` (and for `inf/0`),
`x/inf` is a zero of the XOR of the signs, and otherwise the result is the
rounding (`roundValCpp`, G1 included) of the exact quotient of the scaled
magnitudes.  The circuit computes the quotient of the normalised dividend,
shifted left by `f + 2` bits, by the divisor with a sticky bit for the
remainder, and `div_roundMag` shows that rounds like the exact quotient.

The preconditions beyond the mode literals (B3): the shift distances fit
`std::size_t` (assumption B4, `max e (address_bits f) + 5 ≤ 64`).
-/

import Floatbv.Proof.DivValue
import Floatbv.Impl.Div
import Floatbv.Proof.MulCircuit
import Floatbv.Proof.MulLength
import Floatbv.Proof.Mul

namespace Floatbv

open Flattening

variable (P : PropIface)

theorem div_ab (f : Nat) (hf : 1 ≤ f) :
    addressBits (f + 1) ≤ addressBits f + 2 ∧ addressBits (2 * (f + 1) + 2) ≤ addressBits f + 3 := by
  have h2 := addressBits_ge f
  have h3 := addressBits_pos f
  have h6 : 2 ^ 1 ≤ 2 ^ addressBits f := Nat.pow_le_pow_right (by decide) h3
  have h5 : 2 ^ (addressBits f + 2) = 4 * 2 ^ addressBits f := by rw [Nat.pow_add]; omega
  have h5' : 2 ^ (addressBits f + 3) = 8 * 2 ^ addressBits f := by rw [Nat.pow_add]; omega
  constructor
  · have h1 := addressBits_le (f + 1) (by omega)
    by_cases hc : addressBits f + 2 < addressBits (f + 1)
    · exfalso
      have h4 : 2 ^ (addressBits f + 2) ≤ 2 ^ (addressBits (f + 1) - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · omega
  · have h1 := addressBits_le (2 * (f + 1) + 2) (by omega)
    by_cases hc : addressBits f + 3 < addressBits (2 * (f + 1) + 2)
    · exfalso
      have h4 : 2 ^ (addressBits f + 3) ≤ 2 ^ (addressBits (2 * (f + 1) + 2) - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · omega

/-- The powers the exponent arithmetic of `div` has to fit in. -/
theorem div_pow_facts (sp : FSpec) :
    (2 : Int) ^ (sp.e - 1) * 8 ≤ 2 ^ floatDivExponentWidth sp ∧
    (sp.f : Int) * 4 ≤ 2 ^ floatDivExponentWidth sp := by
  have h2 := addressBits_ge sp.f
  have he := sp.he
  unfold floatDivExponentWidth
  constructor
  · have h1 : 2 ^ (sp.e + 2) ≤ 2 ^ (max sp.e (addressBits sp.f) + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : (2 : Nat) ^ (sp.e + 2) = 2 ^ (sp.e - 1) * 8 := by
      rw [show sp.e + 2 = (sp.e - 1) + 3 by omega, Nat.pow_add]
    rw [h3] at h1
    exact_mod_cast h1
  · have h1 : 2 ^ (addressBits sp.f + 2) ≤ 2 ^ (max sp.e (addressBits sp.f) + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : (2 : Nat) ^ (addressBits sp.f + 2) = 2 ^ addressBits sp.f * 4 := by
      rw [Nat.pow_add]
    rw [h3] at h1
    have : sp.f * 4 ≤ 2 ^ (max sp.e (addressBits sp.f) + 2) := by omega
    exact_mod_cast this

theorem div_expWide (sp : FSpec) (σ : Asg) (u : UFloat)
    (hfl : u.fraction.length = 2 * (sp.f + 1) + 2)
    (hel : u.exponent.length = floatDivExponentWidth sp + 1) : ExpWide sp u σ := by
  have hne : u.exponent ≠ [] := by
    intro h; rw [h] at hel; simp at hel
  have hr := toInt_range σ u.exponent hne
  have hp := div_pow_facts sp
  unfold ExpWide
  rw [hfl]
  rw [hel] at hr ⊢
  simp only [Nat.add_sub_cancel] at hr
  have h1 : floatDivExponentWidth sp + 1 ≤ max (addressBits (2 * (sp.f + 1) + 2))
      (max (floatDivExponentWidth sp + 1) (max (addressBits sp.f) sp.e + 1) + 1) - 1 := by
    have : max (addressBits sp.f) sp.e + 1 ≤ floatDivExponentWidth sp + 1 := by
      unfold floatDivExponentWidth; omega
    omega
  have h2 : (2 : Int) ^ (floatDivExponentWidth sp + 1) ≤ 2 ^ (max (addressBits (2 * (sp.f + 1) + 2))
      (max (floatDivExponentWidth sp + 1) (max (addressBits sp.f) sp.e + 1) + 1) - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) h1
  have h3 : (2 : Int) ^ (floatDivExponentWidth sp + 1) = 2 * 2 ^ floatDivExponentWidth sp := by
    rw [Int.pow_succ]; omega
  have he := sp.he
  have hpos : (2 : Int) ^ (sp.e - 1) ≥ 2 := by
    have : 2 ^ 1 ≤ 2 ^ (sp.e - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  push_cast
  omega

theorem div_sizeOK (sp : FSpec) (u : UFloat) (hfl : u.fraction.length = 2 * (sp.f + 1) + 2)
    (hel : u.exponent.length = floatDivExponentWidth sp + 1)
    (hB4 : max sp.e (addressBits sp.f) + 5 ≤ sizeTBits) : SizeOK sp u := by
  unfold SizeOK
  rw [hfl, hel]
  have := (div_ab sp.f sp.hf).2
  unfold floatDivExponentWidth
  omega

theorem div_sub_enc {s : P.St} {a b : Bv} (hl : a.length = b.length)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (sub P a b s) (fun _ => True) (fun σ r => AddSubRel σ a b true r) := by
  unfold sub
  exact addSub_enc P true hl ha hb

theorem div_addconst_enc (f : Nat) {s : P.St} {a : Bv} (ha : HasBelow.below (P.next s) a) :
    Encodes P s (add P a (buildConstant (f : Int) a.length) s) (fun _ => True)
      (fun σ r => AddSubRel σ a (buildConstant (f : Int) a.length) false r) := by
  unfold add
  exact addSub_enc P false (by rw [length_buildConstant]) ha (below_buildConstant _ _ _)

theorem div_selzero_enc {s : P.St} {c : Lit} {b : Bv} (hc : c.Below (P.next s))
    (hb : HasBelow.below (P.next s) b) :
    Encodes P s (select P c (zeros b.length) b s) (fun _ => True)
      (fun σ r => r.length = b.length ∧
        bits σ r = if c.eval σ then bits σ (zeros b.length) else bits σ b) :=
  (select_enc P c _ _ s (by simp [zeros]) hc (below_zeros _ _) hb).mono fun σ _ ⟨h1, h2⟩ =>
    ⟨by rw [h1]; simp [zeros], h2⟩

theorem divFinish_enc (sp : FSpec) {s : P.St} {mb : ModeBits} {src1 src2 : Bv}
    {u1 u2 : UFloat} {dex q rem : Bv}
    (hmb : mb.Below (P.next s))
    (hu1 : HasBelow.below (P.next s) u1) (hu2 : HasBelow.below (P.next s) u2)
    (hdex : HasBelow.below (P.next s) dex) (hq : HasBelow.below (P.next s) q)
    (hrem : HasBelow.below (P.next s) rem)
    (hfl1 : u1.fraction.length = sp.f + 1) (hfl2 : u2.fraction.length = sp.f + 1)
    (hel1 : u1.exponent.length = sp.e) (hel2 : u2.exponent.length = sp.e)
    (hdexl : dex.length = floatDivExponentWidth sp + 1) (hql : q.length = 2 * sp.f + 3)
    (hB4 : max sp.e (addressBits sp.f) + 5 ≤ sizeTBits) :
    Encodes P s (divFinish P sp mb u1 u2 dex q rem s) (fun _ => True)
      (fun σ r => ∀ δ : Nat,
        (toNat σ u1.fraction ≠ 0 → toInt σ dex = toInt σ u1.exponent - δ) →
        (toNat σ u1.fraction ≠ 0 → 2 ^ sp.f ≤ toNat σ u1.fraction * 2 ^ δ) →
        (toNat σ u1.fraction ≠ 0 → δ ≤ sp.f) →
        (toNat σ u2.fraction ≠ 0 →
          toNat σ q = toNat σ u1.fraction * 2 ^ δ * 2 ^ (sp.f + 2) / toNat σ u2.fraction ∧
          toNat σ rem = toNat σ u1.fraction * 2 ^ δ * 2 ^ (sp.f + 2) % toNat σ u2.fraction) →
        UnpackSpec sp σ src1 u1 → UnpackSpec sp σ src2 u2 →
        r.length = sp.width ∧ ∀ rm, mb.Denotes σ rm →
          decodeBv sp σ r = divSpec sp rm (decodeBv sp σ src1) (decodeBv sp σ src2)) := by
  unfold divFinish
  dsimp only
  have hne1 : u1.exponent ≠ [] := by
    intro h; rw [h] at hel1; have := sp.he; simp at hel1; omega
  have hne2 : u2.exponent ≠ [] := by
    intro h; rw [h] at hel2; have := sp.he; simp at hel2; omega
  have hdexne : dex ≠ [] := by intro h; rw [h] at hdexl; simp at hdexl
  have hx2l : (signExt u2.exponent dex.length).length = floatDivExponentWidth sp + 1 := by
    rw [signExt, length_extension _ _ _ (by rw [hdexl, hel2]; unfold floatDivExponentWidth; omega), hdexl]
  have hx2 : HasBelow.below (P.next s) (signExt u2.exponent dex.length) :=
    below_extension hu2.2.2.2.2.2 _ _
  refine Encodes.bind (isNotZero_enc P hrem) fun l1 b1 => ?_
  refine Encodes.bind (div_sub_enc P (a := dex) (b := signExt u2.exponent dex.length)
    (by rw [hx2l, hdexl]) (HasBelow.mono l1 hdex) (HasBelow.mono l1 hx2)) fun l2 b2 => ?_
  have hsubl : ∀ s', (sub P dex (signExt u2.exponent dex.length) s').1.length =
      floatDivExponentWidth sp + 1 := fun s' => by
    rw [sub, addSub_length P _ _ _ _ (by rw [hx2l, hdexl]), hdexl]
  refine Encodes.bind (div_addconst_enc P sp.f b2) fun l3 b3 => ?_
  have haddl : ∀ s', (add P (sub P dex (signExt u2.exponent dex.length)
      (isNotZero P rem s).2).1 (buildConstant (sp.f : Int) (sub P dex (signExt u2.exponent dex.length)
      (isNotZero P rem s).2).1.length) s').1.length = floatDivExponentWidth sp + 1 := fun s' => by
    rw [add, addSub_length P _ _ _ _ (by rw [length_buildConstant]), hsubl]
  refine Encodes.bind (P.lxor_enc (Lit.Below.mono (by omega) hu1.1)
    (Lit.Below.mono (by omega) hu2.1)) fun l4 b4 => ?_
  refine Encodes.bind (P.land_enc (Lit.below_not.mpr (Lit.Below.mono (by omega) hu1.2.2.2.1))
    (Lit.Below.mono (by omega) hu2.2.2.1)) fun l5 b5 => ?_
  refine Encodes.bind (P.land_enc (Lit.below_not.mpr (Lit.Below.mono (by omega) hu1.2.2.1))
    b5) fun l6 b6 => ?_
  refine Encodes.bind (P.land_enc (Lit.below_not.mpr (Lit.Below.mono (by omega) hu2.2.2.2.1))
    (Lit.below_not.mpr (Lit.Below.mono (by omega) hu2.2.2.1))) fun l7 b7 => ?_
  refine Encodes.bind (P.land_enc (Lit.Below.mono (by omega) hu1.2.1) b7) fun l8 b8 => ?_
  refine Encodes.bind (P.lor_enc (Lit.Below.mono (by omega) b6) b8) fun l9 b9 => ?_
  refine Encodes.bind (P.land_enc (Lit.Below.mono (by omega) hu1.2.2.1)
    (Lit.Below.mono (by omega) hu2.2.2.1)) fun l10 b10 => ?_
  refine Encodes.bind (P.land_enc (Lit.Below.mono (by omega) hu1.2.1)
    (Lit.Below.mono (by omega) hu2.2.1)) fun l11 b11 => ?_
  refine Encodes.bind (P.lor_enc (Lit.Below.mono (by omega) b10) b11) fun l12 b12 => ?_
  refine Encodes.bind (P.lor_enc (Lit.Below.mono (by omega) hu2.2.2.2.1) b12) fun l13 b13 => ?_
  refine Encodes.bind (P.lor_enc (Lit.Below.mono (by omega) hu1.2.2.2.1) b13) fun l14 b14 => ?_
  refine Encodes.bind (P.land_enc (Lit.below_not.mpr (Lit.Below.mono (by omega) hu1.2.2.2.1))
    (Lit.Below.mono (by omega) hu2.2.1)) fun l15 b15 => ?_
  have hfrb : HasBelow.below (P.next (isNotZero P rem s).2) ((isNotZero P rem s).1 :: q) :=
    Bv.below_cons.mpr ⟨b1, HasBelow.mono l1 hq⟩
  have hfrl : (((isNotZero P rem s).1 :: q)).length = 2 * sp.f + 4 := by
    simp only [List.length_cons, hql]
  refine Encodes.bind (div_selzero_enc P (Lit.Below.mono (by omega) b15)
    (HasBelow.mono (by omega) hfrb)) fun l16 b16 => ?_
  have hsell : ∀ c s', (select P c (zeros (((isNotZero P rem s).1 :: q)).length)
      ((isNotZero P rem s).1 :: q) s').1.length = 2 * sp.f + 4 := fun c s' => by
    rw [select_length P _ _ _ _ (by simp [zeros])]; simp [zeros, hfrl]
  refine (muldiv_rap_enc P sp (mb := mb) (ModeBits.Below.mono (by omega) hmb) ?_ ?_ ?_ ?_).mono ?_
  · exact ⟨Lit.Below.mono (by omega) b4, Lit.Below.mono (by omega) b9, trivial,
      Lit.Below.mono (by omega) b14, b16, HasBelow.mono (by omega) b3⟩
  · apply List.ne_nil_of_length_pos; dsimp only; rw [hsell]; omega
  · apply List.ne_nil_of_length_pos; dsimp only; rw [haddl]; omega
  · exact div_sizeOK sp _ (by dsimp only; rw [hsell]; omega) (by dsimp only; rw [haddl]) hB4
  · intro σ _ ⟨hlen, hrap⟩ hsel hfz hnan hn4 hn3 hn2 hn1 hinf hb2 hb1 ha2 ha1 hsg hadd hsub hrem
      δ hexE htop hδ hdiv U1 U2
    refine ⟨hlen, fun rm hD => ?_⟩
    refine (hrap rm hD (div_expWide sp σ _ (by dsimp only; rw [hsell]; omega) (by dsimp only; rw [haddl]))).trans ?_
    refine div_roundVal sp rm σ _ _ u1 u2 _ δ U1.value U2.value U1.nan U1.inf U1.zero U2.nan
      U2.inf U2.zero ?_ ?_ ?_ ?_ ?_ htop ?_ hfl1 hfl2 ?_
    · rw [hn1, hn2] at hn3; rw [hn3] at hn4; rw [hn4] at hnan; exact hnan
    · rw [ha2, ha1, hb2, hb1] at hinf; simp only [Lit.eval_not] at hinf; exact hinf
    · exact hsg
    · intro hn hi
      have := select_toNat hsel.2
      rw [hfz] at this
      simp only [Lit.eval_not, hn, hi, Bool.not_false, Bool.and_self, ite_true, toNat_zeros] at this
      exact this
    · intro hB hnot
      have := select_toNat hsel.2
      rw [hfz] at this
      have hc : (!u1.NaN.eval σ && u2.infinity.eval σ) = false := by
        cases h1 : u1.NaN.eval σ <;> cases h2 : u2.infinity.eval σ <;> simp
        exact hnot ⟨h1, h2⟩
      simp only [Lit.eval_not, hc, Bool.false_eq_true, ite_false, toNat_cons] at this
      obtain ⟨hq', hr'⟩ := hdiv hB
      rw [hrem, hq', hr'] at this
      dsimp only
      refine this.trans ?_
      by_cases h : toNat σ u1.fraction * 2 ^ δ * 2 ^ (sp.f + 2) % toNat σ u2.fraction = 0
      · simp [h, Nat.add_comm]
      · simp [h, Nat.add_comm]
    · intro hne
      have hE1 := hexE hne
      have hδ' := hδ hne
      have r1 := toInt_range σ u1.exponent hne1
      have r2 := toInt_range σ u2.exponent hne2
      rw [hel1] at r1; rw [hel2] at r2
      have hp := div_pow_facts sp
      have hx2v : toInt σ (signExt u2.exponent dex.length) = toInt σ u2.exponent :=
        toInt_signExt σ _ hne2 _ (by rw [hdexl, hel2]; unfold floatDivExponentWidth; omega)
      have hsubv := muldiv_toInt_sub σ hdexne (by rw [hx2l, hdexl]) hsub
        (by rw [hE1, hx2v, hdexl]; simp only [Nat.add_sub_cancel]; omega)
        (by rw [hE1, hx2v, hdexl]; simp only [Nat.add_sub_cancel]; omega)
      rw [hE1, hx2v] at hsubv
      have hsl : (sub P dex (signExt u2.exponent dex.length) (isNotZero P rem s).2).1.length =
          floatDivExponentWidth sp + 1 := hsubl _
      have hsne : (sub P dex (signExt u2.exponent dex.length) (isNotZero P rem s).2).1 ≠ [] := by
        intro h; rw [h] at hsl; simp at hsl
      have hcv := toInt_buildConstant σ (sp.f : Int) (sub P dex (signExt u2.exponent dex.length)
        (isNotZero P rem s).2).1.length (by omega)
        (by rw [hsl]; simp only [Nat.add_sub_cancel]; omega)
        (by rw [hsl]; simp only [Nat.add_sub_cancel]; omega)
      have haddv := muldiv_toInt_add σ hsne (by rw [length_buildConstant]) hadd
        (by rw [hcv, hsubv, hsl]; simp only [Nat.add_sub_cancel]; omega)
        (by rw [hcv, hsubv, hsl]; simp only [Nat.add_sub_cancel]; omega)
      rw [hcv, hsubv] at haddv
      dsimp only
      omega
    · dsimp only; rw [hsell]; omega

theorem divTail_enc (sp : FSpec) {s : P.St} {mb : ModeBits} {src1 src2 : Bv}
    {u1 u2 : UFloat} {dfr dex : Bv}
    (hmb : mb.Below (P.next s))
    (hu1 : HasBelow.below (P.next s) u1) (hu2 : HasBelow.below (P.next s) u2)
    (hdfr : HasBelow.below (P.next s) dfr) (hdex : HasBelow.below (P.next s) dex)
    (hfl1 : u1.fraction.length = sp.f + 1) (hfl2 : u2.fraction.length = sp.f + 1)
    (hel1 : u1.exponent.length = sp.e) (hel2 : u2.exponent.length = sp.e)
    (hdfrl : dfr.length = sp.f + 1) (hdexl : dex.length = floatDivExponentWidth sp + 1)
    (hB4 : max sp.e (addressBits sp.f) + 5 ≤ sizeTBits) :
    Encodes P s (divTail P sp mb u1 u2 dfr dex s) (fun _ => True)
      (fun σ r => ∀ δ : Nat,
        (toNat σ u1.fraction ≠ 0 → toInt σ dex = toInt σ u1.exponent - δ) →
        (toNat σ u1.fraction ≠ 0 → 2 ^ sp.f ≤ toNat σ u1.fraction * 2 ^ δ) →
        (toNat σ u1.fraction ≠ 0 → δ ≤ sp.f) →
        toNat σ dfr = toNat σ u1.fraction * 2 ^ δ →
        UnpackSpec sp σ src1 u1 → UnpackSpec sp σ src2 u2 →
        r.length = sp.width ∧ ∀ rm, mb.Denotes σ rm →
          decodeBv sp σ r = divSpec sp rm (decodeBv sp σ src1) (decodeBv sp σ src2)) := by
  unfold divTail
  dsimp only
  have hdfrne : dfr ≠ [] := by intro h; rw [h] at hdfrl; simp at hdfrl
  have hk : dfr.length * 2 + 1 - dfr.length = sp.f + 2 := by omega
  have hf1l : (zeros (dfr.length * 2 + 1 - dfr.length) ++ dfr).length = 2 * sp.f + 3 := by
    simp only [List.length_append, zeros, List.length_replicate]; omega
  have hf2l : (zeroExt u2.fraction (dfr.length * 2 + 1)).length = 2 * sp.f + 3 := by
    rw [zeroExt, length_extension _ _ _ (by omega)]; omega
  have hf1b : HasBelow.below (P.next s) (zeros (dfr.length * 2 + 1 - dfr.length) ++ dfr) :=
    Bv.below_append.mpr ⟨below_zeros _ _, hdfr⟩
  have hf2b : HasBelow.below (P.next s) (zeroExt u2.fraction (dfr.length * 2 + 1)) :=
    below_extension hu2.2.2.2.2.1 _ _
  have hf1ne : zeros (dfr.length * 2 + 1 - dfr.length) ++ dfr ≠ [] := by
    intro h; rw [h] at hf1l; simp at hf1l
  refine Encodes.bind (unsignedDivider_enc P (by rw [hf1l, hf2l]) hf1ne hf1b hf2b) fun l1 b1 => ?_
  have hdl := muldiv_unsignedDivider_length P (zeros (dfr.length * 2 + 1 - dfr.length) ++ dfr)
    (zeroExt u2.fraction (dfr.length * 2 + 1)) s
  rw [hf1l] at hdl
  refine (divFinish_enc P sp (src1 := src1) (src2 := src2) (ModeBits.Below.mono l1 hmb)
    (HasBelow.mono l1 hu1) (HasBelow.mono l1 hu2) (HasBelow.mono l1 hdex) b1.1 b1.2 hfl1 hfl2
    hel1 hel2 hdexl hdl.1 hB4).mono ?_
  intro σ _ hfin hdiv δ hexE htop hδ hdn U1 U2
  refine hfin δ hexE htop hδ ?_ U1 U2
  intro hB
  have hA : toNat σ (zeros (dfr.length * 2 + 1 - dfr.length) ++ dfr) =
      toNat σ u1.fraction * 2 ^ δ * 2 ^ (sp.f + 2) := by
    rw [toNat_append, toNat_zeros, hdn]
    simp only [zeros, List.length_replicate, hk]
    rw [Nat.zero_add, Nat.mul_comm]
  have hB' : toNat σ (zeroExt u2.fraction (dfr.length * 2 + 1)) = toNat σ u2.fraction := by
    rw [zeroExt, toNat_zeroExtension _ _ _ (by omega)]
  rw [← hB'] at hB ⊢
  rw [← hA]
  exact hdiv.2.2 hB

theorem divBody_enc (sp : FSpec) {s : P.St} {mb : ModeBits} {src1 src2 : Bv}
    {u1 u2 : UFloat}
    (hmb : mb.Below (P.next s))
    (hu1 : HasBelow.below (P.next s) u1) (hu2 : HasBelow.below (P.next s) u2)
    (hfl1 : u1.fraction.length = sp.f + 1) (hfl2 : u2.fraction.length = sp.f + 1)
    (hel1 : u1.exponent.length = sp.e) (hel2 : u2.exponent.length = sp.e)
    (hB4 : max sp.e (addressBits sp.f) + 5 ≤ sizeTBits) :
    Encodes P s (divBody P sp mb u1 u2 s) (fun _ => True)
      (fun σ r => UnpackSpec sp σ src1 u1 → UnpackSpec sp σ src2 u2 →
        r.length = sp.width ∧ ∀ rm, mb.Denotes σ rm →
          decodeBv sp σ r = divSpec sp rm (decodeBv sp σ src1) (decodeBv sp σ src2)) := by
  unfold divBody
  dsimp only
  have hne1 : u1.exponent ≠ [] := by
    intro h; rw [h] at hel1; have := sp.he; simp at hel1; omega
  have hfne1 : u1.fraction ≠ [] := by
    intro h; rw [h] at hfl1; simp at hfl1
  have hW : floatDivExponentWidth sp = max sp.e (addressBits sp.f) + 2 := rfl
  have hx0l : (signExt u1.exponent (floatDivExponentWidth sp)).length =
      floatDivExponentWidth sp := length_extension _ _ _ (by rw [hW, hel1]; omega)
  have hx0 : HasBelow.below (P.next s) (signExt u1.exponent (floatDivExponentWidth sp)) :=
    below_extension hu1.2.2.2.2.2 _ _
  have hx0ne : signExt u1.exponent (floatDivExponentWidth sp) ≠ [] := by
    intro h; rw [h] at hx0l; simp at hx0l; rw [hW] at hx0l; omega
  have hab := div_ab sp.f sp.hf
  have hNl : ∀ s', (normalizationShift P u1.fraction (signExt u1.exponent (floatDivExponentWidth sp))
      s').1.1.length = sp.f + 1 ∧ (normalizationShift P u1.fraction
        (signExt u1.exponent (floatDivExponentWidth sp)) s').1.2.length =
        floatDivExponentWidth sp + 1 := fun s' => by
    have := normalizationShift_length P u1.fraction (signExt u1.exponent (floatDivExponentWidth sp))
      s' hfne1
    rw [hfl1, hx0l] at this
    refine ⟨this.1, ?_⟩
    rw [this.2]; unfold floatDivExponentWidth; omega
  refine Encodes.bind (normalizationShift_enc P hu1.2.2.2.2.1 hx0 hfne1 hx0ne) fun l1 b1 => ?_
  refine (divTail_enc P sp (src1 := src1) (src2 := src2) (ModeBits.Below.mono l1 hmb)
    (HasBelow.mono l1 hu1) (HasBelow.mono l1 hu2) b1.1 b1.2 hfl1 hfl2 hel1 hel2 (hNl _).1
    (hNl _).2 hB4).mono ?_
  intro σ _ htail ⟨_, _, δ, hv, hnz⟩ U1 U2
  have hp := div_pow_facts sp
  have r1 := toInt_range σ u1.exponent hne1
  rw [hel1] at r1
  have hx0v : toInt σ (signExt u1.exponent (floatDivExponentWidth sp)) = toInt σ u1.exponent :=
    toInt_signExt σ _ hne1 _ (by rw [hW, hel1]; omega)
  have hlt := toNat_lt σ (normalizationShift P u1.fraction
    (signExt u1.exponent (floatDivExponentWidth sp)) s).1.1
  rw [(hNl _).1] at hlt
  have hne' : toNat σ u1.fraction ≠ 0 → toNat σ u1.fraction * 2 ^ δ < 2 ^ (sp.f + 1) := by
    intro hne; rw [← hv]; exact hlt
  refine htail δ ?_ ?_ ?_ hv U1 U2
  · intro hne
    have hr := (hnz hne).2
    have hmax : max (addressBits (sp.f + 1)) (floatDivExponentWidth sp + 1) =
        floatDivExponentWidth sp + 1 := by unfold floatDivExponentWidth; omega
    rw [hfl1, hx0l, hx0v, hmax] at hr
    exact hr (by simp only [Nat.add_sub_cancel]; push_cast; omega)
  · intro hne
    have := (hnz hne).1
    rw [hfl1, hv] at this
    simpa using this
  · intro hne
    have h1 := hne' hne
    have h2 : 2 ^ δ ≤ toNat σ u1.fraction * 2 ^ δ := by
      have : 1 ≤ toNat σ u1.fraction := Nat.pos_of_ne_zero hne
      calc 2 ^ δ = 1 * 2 ^ δ := (Nat.one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ this
    by_cases hc : δ ≤ sp.f
    · exact hc
    · have : 2 ^ (sp.f + 1) ≤ 2 ^ δ := Nat.pow_le_pow_right (by decide) (by omega)
      omega

/-- `float_utilst::div` is IEEE division: the result decodes to `divSpec` of
the values the operands denote, in the rounding mode the mode literals
denote.  Hypotheses: the operands are patterns of the format and mention
allocated variables, and the shift distances fit `std::size_t`
(`max e (address_bits f) + 5 ≤ 64`). -/
theorem div_enc (sp : FSpec) {s : P.St} {mb : ModeBits} {src1 src2 : Bv}
    (hmb : mb.Below (P.next s)) (hw1 : WF sp src1) (hw2 : WF sp src2)
    (hb1 : HasBelow.below (P.next s) src1) (hb2 : HasBelow.below (P.next s) src2)
    (hB4 : max sp.e (addressBits sp.f) + 5 ≤ sizeTBits) :
    Encodes P s (div P sp mb src1 src2 s) (fun _ => True)
      (fun σ r => r.length = sp.width ∧ ∀ rm, mb.Denotes σ rm →
        decodeBv sp σ r = divSpec sp rm (decodeBv sp σ src1) (decodeBv sp σ src2)) := by
  unfold div
  dsimp only
  refine Encodes.bind (unpack_enc P sp hw1 hb1) fun l1 b1 => ?_
  refine Encodes.bind (unpack_enc P sp hw2 (HasBelow.mono l1 hb2)) fun l2 b2 => ?_
  refine (divBody_enc P sp (src1 := src1) (src2 := src2) (ModeBits.Below.mono (by omega) hmb)
    (HasBelow.mono l2 b1) b2 (unpack_fraction_length P sp hw1 s)
    (unpack_fraction_length P sp hw2 _) (unpack_exponent_length P sp hw1 s)
    (unpack_exponent_length P sp hw2 _) hB4).mono ?_
  intro σ _ h U2 U1
  exact h U1 U2

end Floatbv
