/-
Module: `round_to_integral` is IEEE `roundToIntegral`

`roundToIntegral_enc`: for a pattern `src` of `f + e + 1` bits and the
rounding-mode literals `mb` denoting the mode `rm`, `round_to_integral`
returns the pattern of `roundIntegral sp rm (decode src)`
(`Spec/Integral.lean`): NaN, infinities and zeros are unchanged, as are
values of magnitude `2^f` or more; the others are rounded to an integer in
the mode.
-/

import Floatbv.Proof.RtiCircuit

namespace Floatbv

open Flattening

variable (P : PropIface) (sp : FSpec) (mb : ModeBits)

theorem one_value :
    (oneConst sp).fraction % 2 ^ sp.f + 2 ^ sp.f * (if 2 ^ sp.f ≤ (oneConst sp).fraction %
      2 ^ (sp.f + 1) then (((oneConst sp).exponent + sp.bias) % (2 : Int) ^ sp.e).toNat else 0) +
      2 ^ (sp.f + sp.e) * (oneConst sp).sign.toNat = sp.bias * 2 ^ sp.f := by
  have hpf := two_pow_pos sp.f
  have hb : ((0 + (sp.bias : Int)) % (2 : Int) ^ sp.e).toNat = sp.bias := by
    have := bias_lt sp
    have h2 := two_pow_e sp
    have h5 : ((2 ^ sp.e : Nat) : Int) = (2 : Int) ^ sp.e := by push_cast; rfl
    have : (sp.bias : Int) < (2 : Int) ^ sp.e := by rw [← h5]; exact_mod_cast (by omega)
    rw [Int.zero_add, Int.emod_eq_of_lt (by omega) this]; simp
  have h1 : 2 ^ sp.f % 2 ^ (sp.f + 1) = 2 ^ sp.f :=
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  simp only [oneConst, Nat.mod_self, h1, Nat.le_refl, ite_true, hb, Bool.toNat_false, Nat.mul_zero]
  rw [Nat.zero_add, Nat.add_zero, Nat.mul_comm]

theorem half_value :
    (halfConst sp).fraction % 2 ^ sp.f + 2 ^ sp.f * (if 2 ^ sp.f ≤ (halfConst sp).fraction %
      2 ^ (sp.f + 1) then (((halfConst sp).exponent + sp.bias) % (2 : Int) ^ sp.e).toNat else 0) +
      2 ^ (sp.f + sp.e) * (halfConst sp).sign.toNat = halfVal sp := by
  have hpf := two_pow_pos sp.f
  unfold halfConst halfVal
  by_cases h : 2 ≤ sp.bias
  · rw [ite_pos' h, ite_pos' h]
    have hb : ((-1 + (sp.bias : Int)) % (2 : Int) ^ sp.e).toNat = sp.bias - 1 := by
      have := bias_lt sp
      have h2 := two_pow_e sp
      have h5 : ((2 ^ sp.e : Nat) : Int) = (2 : Int) ^ sp.e := by push_cast; rfl
      have h6 : (sp.bias : Int) < ((2 ^ sp.e : Nat) : Int) := by exact_mod_cast (by omega : sp.bias < 2 ^ sp.e)
      have : (-1 + (sp.bias : Int)) < (2 : Int) ^ sp.e := by rw [← h5]; omega
      rw [Int.emod_eq_of_lt (by omega) this]; omega
    have h1 : 2 ^ sp.f % 2 ^ (sp.f + 1) = 2 ^ sp.f :=
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    simp only [Nat.mod_self, h1, Nat.le_refl, ite_true, hb, Bool.toNat_false, Nat.mul_zero]
    rw [Nat.zero_add, Nat.add_zero, Nat.mul_comm]
  · rw [ite_neg' h, ite_neg' h]
    have hlt : 2 ^ (sp.f - 1) < 2 ^ sp.f :=
      Nat.pow_lt_pow_right (by decide) (by have := sp.hf; omega)
    have h1 : 2 ^ (sp.f - 1) % 2 ^ sp.f = 2 ^ (sp.f - 1) := Nat.mod_eq_of_lt hlt
    have h2 : 2 ^ (sp.f - 1) % 2 ^ (sp.f + 1) = 2 ^ (sp.f - 1) :=
      Nat.mod_eq_of_lt (Nat.lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by omega)))
    simp only [h1, h2, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
    rw [ite_neg' (by omega)]
    simp

theorem exponent_value (σ : Asg) (biased sel r : Bv) (c : Lit) (E expW : Nat)
    (hbl : biased.length = sp.e) (hE : toNat σ biased = E) (hEl : E < 2 ^ sp.e)
    (hc : c.eval σ = decide (E = 0)) (hexpW : sp.e + 2 ≤ expW)
    (hsel : bits σ sel = if c.eval σ then bits σ (buildConstant (1 : Int) expW)
      else bits σ (zeroExt biased expW))
    (hr : AddSubRel σ sel (buildConstant (sp.bias : Int) expW) true r) (hsl : sel.length = expW) :
    toInt σ r = (if E = 0 then 1 else (E : Int)) - sp.bias := by
  obtain ⟨hl, hv⟩ := hr
  rw [hsl] at hl hv
  simp only [ite_true] at hv
  have hseln := select_toNat hsel
  have h1 : toNat σ (buildConstant (1 : Int) expW) = 1 % 2 ^ expW :=
    toNat_buildConstant_nat_u σ 1 expW
  have h1' : 1 % 2 ^ expW = 1 := Nat.mod_eq_of_lt (by
    have : 2 ^ 1 ≤ 2 ^ expW := Nat.pow_le_pow_right (by decide) (by omega)
    omega)
  have hz : toNat σ (zeroExt biased expW) = toNat σ biased :=
    toNat_zeroExtension σ biased expW (by omega)
  have hbn := toNat_buildConstant_int σ (sp.bias : Int) expW
  have hbb : (sp.bias : Int) % (2 : Int) ^ expW = sp.bias := by
    apply Int.emod_eq_of_lt (by omega)
    have h4 : 2 ^ sp.e ≤ 2 ^ expW := Nat.pow_le_pow_right (by decide) (by omega)
    have := bias_lt sp
    have h2 := two_pow_e sp
    have h6 : ((2 ^ expW : Nat) : Int) = (2 : Int) ^ expW := by push_cast; rfl
    rw [← h6]; exact_mod_cast (by omega : sp.bias < 2 ^ expW)
  rw [hbb] at hbn
  have hbias : sp.bias + 1 = 2 ^ (sp.e - 1) := by
    unfold FSpec.bias; have := two_pow_pos (sp.e - 1); omega
  have hee := two_pow_e sp
  have hW : 2 ^ sp.e * 4 ≤ 2 ^ expW := by
    have : 2 ^ (sp.e + 2) ≤ 2 ^ expW := Nat.pow_le_pow_right (by decide) hexpW
    rw [Nat.pow_add] at this; omega
  obtain ⟨n, hn⟩ : ∃ n, expW = n + 1 := ⟨expW - 1, by omega⟩
  have hM : (2 : Int) ^ expW = (2 : Int) ^ (n + 1) := by rw [hn]
  have hpow : ((2 ^ expW : Nat) : Int) = (2 : Int) ^ expW := by push_cast; rfl
  have hpown : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by push_cast; rfl
  have hpe : (((2 ^ sp.e : Nat)) : Int) = (2 : Int) ^ sp.e := by push_cast; rfl
  have hn2 : 2 ^ expW = 2 * 2 ^ n := by rw [hn, Nat.pow_succ]; omega
  have hr' : r.length = n + 1 := by rw [hl, hn]
  have hseli : (toNat σ sel : Int) = (if E = 0 then (1 : Int) else (E : Int)) := by
    rw [hseln]
    by_cases h0 : E = 0
    · have : c.eval σ = true := by rw [hc]; simp [h0]
      rw [this]; simp [h0, h1, h1']
    · have : c.eval σ = false := by rw [hc]; simp [h0]
      rw [this]; simp [h0, hz, hE]
  rw [hseli, hbn] at hv
  have hE' : (E : Int) < ((2 ^ sp.e : Nat) : Int) := by exact_mod_cast hEl
  have hW' : ((2 ^ sp.e * 4 : Nat) : Int) ≤ ((2 ^ expW : Nat) : Int) := by exact_mod_cast hW
  have hbias' : ((sp.bias : Nat) : Int) + 1 = ((2 ^ (sp.e - 1) : Nat) : Int) := by
    exact_mod_cast hbias
  have hee' : ((2 ^ sp.e : Nat) : Int) = 2 * ((2 ^ (sp.e - 1) : Nat) : Int) := by
    exact_mod_cast hee
  have := toInt_of_emod σ r n hr' ((if E = 0 then (1 : Int) else (E : Int)) - sp.bias) (by
      rw [hv, hM, Int.sub_eq_add_neg]) (by
      have : (0 : Nat) < 2 ^ (sp.e - 1) := two_pow_pos _
      split <;> omega) (by
      have : (0 : Nat) < 2 ^ (sp.e - 1) := two_pow_pos _
      split <;> omega)
  exact this

theorem toInt_const_f (σ : Asg) (f w : Nat) (hf : f < 2 ^ (w - 1)) (hw : 1 ≤ w) :
    toInt σ (buildConstant (f : Int) w) = f := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hf
  refine toInt_of_emod σ _ n (length_buildConstant _ _) f ?_ (by
    have : (0 : Int) ≤ f := by omega
    have : (0 : Int) < (2 : Int) ^ n := by exact_mod_cast two_pow_pos n
    omega) (by exact_mod_cast hf)
  exact (toNat_buildConstant_int σ (f : Int) (n + 1)).symm

set_option maxHeartbeats 10000000 in
theorem roundToIntegral_enc {s : P.St} (rm : RM) {src : Bv} (hw : WF sp src)
    (hbs : HasBelow.below (P.next s) src) (hmb : mb.Below (P.next s))
    (hd : max sp.e (addressBits sp.f) + 2 ≤ sizeTBits) :
    Encodes P s (roundToIntegral P sp mb src s) (fun _ => True)
      (fun σ r => mb.Denotes σ rm → r.length = sp.width ∧
        decodeBv sp σ r = roundIntegral sp rm (decodeBv sp σ src)) := by
  have hne := WF.ne_nil sp hw
  obtain ⟨L, m, rfl⟩ := concat_of_ne_nil hne
  have hexW := expW_le_width sp
  have hf1 := sp.hf
  have he2 := sp.he
  have hexl : (getExponent sp (L ++ [m])).length = sp.e := by
    rw [getExponent_eq sp _ hw]; exact length_expBits sp _ hw
  have hexb : ∀ n, HasBelow.below n (L ++ [m]) → HasBelow.below n (getExponent sp (L ++ [m])) := by
    intro n h; rw [getExponent_eq sp _ hw]; exact below_expBits sp h
  have hmagl : (L ++ [Lit.const false]).length = sp.width := by
    have : L.length = sp.f + sp.e := by unfold WF FSpec.width at hw; simp at hw; omega
    simp [FSpec.width]; omega
  have hmagb : HasBelow.below (P.next s) (L ++ [Lit.const false]) :=
    Bv.below_append.mpr ⟨(Bv.below_append.mp hbs).1, Bv.below_cons.mpr ⟨trivial, Bv.below_nil _⟩⟩
  have hmagne : (L ++ [Lit.const false]) ≠ [] := by simp
  have hexpl : (buildConstant (1 : Int) (max sp.e (addressBits sp.f) + 2)).length =
      (zeroExt (getExponent sp (L ++ [m])) (max sp.e (addressBits sp.f) + 2)).length := by
    rw [length_buildConstant]; unfold zeroExt
    rw [length_extension_u _ _ _ (by rw [hexl]; omega)]
  unfold roundToIntegral
  simp only [dropLast_concat']
  have hz := fIsZero_enc P sp hw hbs
  generalize fIsZero P (L ++ [m]) s = z at hz ⊢
  refine Encodes.bind hz fun l1 b1 => ?_
  have hn := fIsNaN_enc P sp hw (HasBelow.mono l1 hbs)
  generalize fIsNaN P sp (L ++ [m]) z.2 = n at hn ⊢
  refine Encodes.bind hn fun l2 b2 => ?_
  have hi := fIsInfinity_enc P sp (s := n.2) hw (HasBelow.mono (by omega) hbs)
  generalize fIsInfinity P sp (L ++ [m]) n.2 = i at hi ⊢
  refine Encodes.bind hi fun l3 b3 => ?_
  have hsp : Encodes P i.2 (P.lorL [z.1, n.1, i.1] i.2) (fun _ => True)
      (fun σ o => o.eval σ = [z.1, n.1, i.1].any (Lit.eval σ)) :=
    P.lorL_enc (by
      simp only [HasBelow.list_cons, HasBelow.list_nil, and_true, HasBelow.lit_iff]
      exact ⟨b1.mono (by omega), b2.mono (by omega), b3⟩)
  generalize P.lorL [z.1, n.1, i.1] i.2 = sp' at hsp ⊢
  refine Encodes.bind hsp fun l4 b4 => ?_
  have hden := isZero_enc P (s := sp'.2) (hexb _ (HasBelow.mono (by omega) hbs))
  generalize isZero P (getExponent sp (L ++ [m])) sp'.2 = den at hden ⊢
  refine Encodes.bind hden fun l5 b5 => ?_
  have hsel := select_enc P den.1 (buildConstant (1 : Int) (max sp.e (addressBits sp.f) + 2))
    (zeroExt (getExponent sp (L ++ [m])) (max sp.e (addressBits sp.f) + 2)) den.2 hexpl b5
    (below_buildConstant _ _ _)
    (below_extension_u (hexb _ (HasBelow.mono (by omega) hbs)) _ _)
  have hsell : (select P den.1 (buildConstant (1 : Int) (max sp.e (addressBits sp.f) + 2))
      (zeroExt (getExponent sp (L ++ [m])) (max sp.e (addressBits sp.f) + 2)) den.2).1.length =
      max sp.e (addressBits sp.f) + 2 := by
    rw [select_length P _ _ _ _ hexpl, length_buildConstant]
  generalize select P den.1 (buildConstant (1 : Int) (max sp.e (addressBits sp.f) + 2))
    (zeroExt (getExponent sp (L ++ [m])) (max sp.e (addressBits sp.f) + 2)) den.2 = sel
    at hsel hsell ⊢
  refine Encodes.bind hsel fun l6 b6 => ?_
  have hsl1 : sel.1.length = (buildConstant (sp.bias : Int) (max sp.e (addressBits sp.f) + 2)).length := by
    rw [hsell, length_buildConstant]
  have hex1 : Encodes P sel.2 (sub P sel.1 (buildConstant (sp.bias : Int)
      (max sp.e (addressBits sp.f) + 2)) sel.2) (fun _ => True)
      (fun σ r => AddSubRel σ sel.1 (buildConstant (sp.bias : Int)
        (max sp.e (addressBits sp.f) + 2)) true r) :=
    addSub_enc P true hsl1 b6 (below_buildConstant _ _ _)
  have hexl2 : (sub P sel.1 (buildConstant (sp.bias : Int) (max sp.e (addressBits sp.f) + 2))
      sel.2).1.length = max sp.e (addressBits sp.f) + 2 := by
    unfold sub; rw [addSub_length P _ _ true _ hsl1, hsell]
  generalize sub P sel.1 (buildConstant (sp.bias : Int) (max sp.e (addressBits sp.f) + 2)) sel.2
    = ex at hex1 hexl2 ⊢
  refine Encodes.bind hex1 fun l7 b7 => ?_
  have hflt : sp.f < 2 ^ (max sp.e (addressBits sp.f) + 2 - 1) := by
    have h1 := le_two_pow_addressBits sp.f
    have h2 : 2 ^ (addressBits sp.f + 1) ≤ 2 ^ (max sp.e (addressBits sp.f) + 2 - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at h2; omega
  have hlt : Encodes P ex.2 (signedLessThan P ex.1
      (buildConstant (sp.f : Int) (max sp.e (addressBits sp.f) + 2)) ex.2) (fun _ => True)
      (fun σ o => o.eval σ = cmpSpec false .signed σ ex.1
        (buildConstant (sp.f : Int) (max sp.e (addressBits sp.f) + 2))) :=
    ltOrLe_enc P false .signed (by rw [hexl2, length_buildConstant])
      (by intro h; rw [h] at hexl2; simp at hexl2) b7 (below_buildConstant _ _ _)
  generalize signedLessThan P ex.1 (buildConstant (sp.f : Int) (max sp.e (addressBits sp.f) + 2))
    ex.2 = lt at hlt ⊢
  refine Encodes.bind hlt fun l8 b8 => ?_
  have hone := buildConstantF_enc P sp (s := lt.2) (oneConst sp) rfl rfl
  have honel : (buildConstantF P sp (oneConst sp) lt.2).1.length = sp.width :=
    length_buildConstantF P sp _ _
  generalize buildConstantF P sp (oneConst sp) lt.2 = one at hone honel ⊢
  refine Encodes.bind hone fun l9 b9 => ?_
  have hhalfN : (halfConst sp).NaN = false := by unfold halfConst; split <;> rfl
  have hhalfI : (halfConst sp).infinity = false := by unfold halfConst; split <;> rfl
  have hhalf := buildConstantF_enc P sp (s := one.2) (halfConst sp) hhalfN hhalfI
  have hhalfl : (buildConstantF P sp (halfConst sp) one.2).1.length = sp.width :=
    length_buildConstantF P sp _ _
  generalize buildConstantF P sp (halfConst sp) one.2 = half at hhalf hhalfl ⊢
  refine Encodes.bind hhalf fun l10 b10 => ?_
  have hab : Encodes P half.2 (unsignedLessThan P (L ++ [Lit.const false]) one.1 half.2)
      (fun _ => True) (fun σ o => o.eval σ = cmpSpec false .unsigned σ (L ++ [Lit.const false])
        one.1) :=
    ltOrLe_enc P false .unsigned (hmagl.trans honel.symm) hmagne
      (HasBelow.mono (by omega) hmagb) (HasBelow.mono (by omega) b9)
  generalize unsignedLessThan P (L ++ [Lit.const false]) one.1 half.2 = ab at hab ⊢
  refine Encodes.bind hab fun l11 b11 => ?_
  have hmain := roundToIntegralMain_enc P sp mb (s := ab.2) rm (L ++ [m]) sp'.1 lt.1.not ex.1
    one.1 half.1 ab.1 hw (HasBelow.mono (by omega) hbs) (Lit.Below.mono (by omega) b4)
    (Lit.below_not.mpr (Lit.Below.mono (by omega) b8)) (HasBelow.mono (by omega) b7)
    (HasBelow.mono (by omega) b9) (HasBelow.mono (by omega) b10) b11 hexl2 honel hhalfl
    (ModeBits.Below.mono' (by omega) hmb) hd
  refine hmain.mono ?_
  intro σ _ hm r_ab r_half r_one r_lt r_ex r_sel r_den r_sp r_i r_n r_z hdn
  refine hm ?_ hdn
  have hEfield : toNat σ (getExponent sp (L ++ [m])) = expField sp (bits σ (L ++ [m])) := by
    rw [getExponent_eq sp _ hw, expField_eq]
  have hEl := expField_lt sp σ (L ++ [m]) hw
  have hden' : den.1.eval σ = decide (expField sp (bits σ (L ++ [m])) = 0) := by
    rw [r_den, hEfield]
  have hexpv : toInt σ ex.1 = (if expField sp (bits σ (L ++ [m])) = 0 then 1
      else (expField sp (bits σ (L ++ [m])) : Int)) - sp.bias :=
    exponent_value sp σ _ sel.1 ex.1 den.1 _ _ hexl hEfield hEl hden' (by omega)
      r_sel.2 r_ex hsell
  have hf2 := toInt_const_f σ sp.f (max sp.e (addressBits sp.f) + 2) hflt (by omega)
  have hone' : toNat σ one.1 = sp.bias * 2 ^ sp.f := by rw [r_one.2]; exact one_value sp
  have hhalf' : toNat σ half.1 = halfVal sp := by rw [r_half.2]; exact half_value sp
  refine ⟨?_, hexpv, ?_, hone', hhalf', ?_⟩
  · rw [r_sp]
    simp only [List.any_cons, List.any_nil, Bool.or_false, r_z, r_n, r_i, Bool.or_assoc]
  · rw [Lit.eval_not, r_lt, cmpSpec, hf2]
    by_cases h : toInt σ ex.1 < sp.f <;> simp [h] <;> omega
  · rw [r_ab, cmpSpec, dropLast_concat', toNat_mag, hone']
    simp

end Floatbv
