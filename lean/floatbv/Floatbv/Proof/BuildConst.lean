/-
Module: `build_constant` of a finite value

`buildConstantF_enc`: `build_constant` of an `ieee_float_valuet` that is
neither NaN nor infinite gives the pattern with sign `c.sign`, fraction
field `c.fraction mod 2^f`, and exponent field `(c.exponent + bias) mod 2^e`
if `c.fraction` has its hidden bit (bit `f`) set, and `0` otherwise.  It
goes through `bias` and `pack` with constant literals, and the proof only
needs the case in which `NaN` and `infinity` are constant `false`.
-/

import Floatbv.Impl.RoundToIntegral
import Floatbv.Proof.RtiVec

namespace Floatbv

open Flattening

variable (P : PropIface) (sp : FSpec)

theorem lorAll_gate_enc (c : Lit) : ∀ (xs : Bv) (s : P.St), c.Below (P.next s) →
    HasBelow.below (P.next s) xs →
    Encodes P s (lorAll P c xs s) (fun _ => True)
      (fun σ r => r.length = xs.length ∧
        bits σ r = (bits σ xs).map (fun b => b || c.eval σ))
  | [], s, _, _ => Encodes.pure (Bv.below_nil _) (fun σ => ⟨rfl, rfl⟩)
  | x :: xs, s, hc, hx => by
    rw [Bv.below_cons] at hx
    simp only [lorAll]
    refine Encodes.bind (P.lor_enc hx.1 hc) fun l1 b1 => ?_
    refine Encodes.bind (lorAll_gate_enc c xs _ (hc.mono l1) (HasBelow.mono l1 hx.2))
      fun l2 b2 => ?_
    refine Encodes.pure (Bv.below_cons.mpr ⟨b1.mono l2, b2⟩) ?_
    intro σ ⟨hlen, hv⟩ e
    simp [hlen, hv, e]

theorem pack_arith (σ : Asg) (sg ion f0 sign : Lit) (fr ex fraction exponent : Bv)
    (hf1 : 1 ≤ sp.f) (hfl' : (fraction.take sp.f).length = sp.f)
    (hel' : (exponent.take sp.e).length = sp.e)
    (e1 : sg.eval σ = if (Lit.const false).eval σ = true then (Lit.const false).eval σ
      else sign.eval σ)
    (e2 : ion.eval σ = ((Lit.const false).eval σ || (Lit.const false).eval σ))
    (e3 : fr.length = (fraction.take sp.f).length ∧
      bits σ fr = (bits σ (fraction.take sp.f)).map (fun b => b && (ion.not).eval σ))
    (e4 : f0.eval σ = ((fr.headD (Lit.const false)).eval σ || (Lit.const false).eval σ))
    (e5 : ex.length = (exponent.take sp.e).length ∧
      bits σ ex = (bits σ (exponent.take sp.e)).map (fun b => b || ion.eval σ)) :
    (f0 :: fr.tail ++ ex ++ [sg]).length = sp.width ∧
      toNat σ (f0 :: fr.tail ++ ex ++ [sg]) = toNat σ (fraction.take sp.f) +
        2 ^ sp.f * toNat σ (exponent.take sp.e) + 2 ^ (sp.f + sp.e) * (sign.eval σ).toNat := by
  simp only [Lit.eval_const, Bool.or_self, Bool.false_eq_true, ite_false] at e1 e2
  rw [e2] at e5
  simp only [Lit.eval_not, e2] at e3
  simp only [Bool.not_false, Bool.and_true, Bool.or_false, List.map_id'] at e3 e5
  obtain ⟨hl3, hb3⟩ := e3
  obtain ⟨hl5, hb5⟩ := e5
  have hfr : toNat σ fr = toNat σ (fraction.take sp.f) := by unfold toNat; rw [hb3]
  have hex : toNat σ ex = toNat σ (exponent.take sp.e) := by unfold toNat; rw [hb5]
  have hlfr : fr.length = sp.f := hl3.trans hfl'
  have hle : ex.length = sp.e := hl5.trans hel'
  cases fr with
  | nil => simp at hlfr; omega
  | cons a as =>
    simp only [List.headD_cons, Lit.eval_const, Bool.or_false] at e4
    have hcons : toNat σ (f0 :: as) = toNat σ (a :: as) := by
      rw [toNat_cons, toNat_cons, e4]
    have hl : (f0 :: as).length = sp.f := by simpa using hlfr
    have hs : toNat σ [sg] = (sign.eval σ).toNat := by simp [e1]
    have hexp : f0 :: List.tail (a :: as) ++ ex ++ [sg] = ((f0 :: as) ++ ex) ++ [sg] := rfl
    rw [hexp]
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, hl, hle, List.length_singleton, FSpec.width]
    · rw [toNat_append, toNat_append, hcons, hfr, hex, hs]
      simp only [List.length_append, hl, hle]

/-- `pack` of an unpacked float that is neither NaN nor infinity: the
fraction, the exponent and the sign, concatenated. -/
theorem pack_finite_enc {s : P.St} (u : UFloat) (hN : u.NaN = Lit.const false)
    (hI : u.infinity = Lit.const false) (hfl : sp.f ≤ u.fraction.length)
    (hel : sp.e ≤ u.exponent.length) (hb : HasBelow.below (P.next s) u) :
    Encodes P s (pack P sp u s) (fun _ => True)
      (fun σ r => r.length = sp.width ∧
        toNat σ r = toNat σ (u.fraction.take sp.f) + 2 ^ sp.f * toNat σ (u.exponent.take sp.e) +
          2 ^ (sp.f + sp.e) * (u.sign.eval σ).toNat) := by
  obtain ⟨hsg, hinf, hz, hnan, hfr, hex⟩ := hb
  have hf1 := sp.hf
  unfold pack
  rw [hN, hI]
  have hfl' : (u.fraction.take sp.f).length = sp.f := by simp; omega
  have hel' : (u.exponent.take sp.e).length = sp.e := by simp; omega
  refine Encodes.bind (P.lselect_enc (Lit.below_const _ false) (Lit.below_const _ false) hsg)
    fun l1 b1 => ?_
  refine Encodes.bind (P.lor_enc (Lit.below_const _ false) (Lit.below_const _ false))
    fun l2 b2 => ?_
  refine Encodes.bind (landAll_gate_enc P _ _ _ (Lit.below_not.mpr b2)
    (HasBelow.mono (Nat.le_trans l1 l2) (below_take (k := sp.f) hfr))) fun l3 b3 => ?_
  refine Encodes.bind (P.lor_enc (below_headD_u b3) (Lit.below_const _ false)) fun l4 b4 => ?_
  refine Encodes.bind (lorAll_gate_enc P _ _ _ (b2.mono (Nat.le_trans l3 l4))
    (HasBelow.mono (by omega) (below_take (k := sp.e) hex))) fun l5 b5 => ?_
  refine Encodes.pure ?_ ?_
  · refine Bv.below_append.mpr ⟨Bv.below_append.mpr ⟨Bv.below_cons.mpr ⟨b4.mono l5, ?_⟩, b5⟩,
      Bv.below_cons.mpr ⟨b1.mono (by omega), Bv.below_nil _⟩⟩
    exact HasBelow.mono (by omega) (fun l hl => b3 l (List.mem_of_mem_tail hl))
  · intro σ e5 e4 e3 e2 e1
    exact pack_arith sp σ _ _ _ _ _ _ _ _ hf1 hfl' hel' e1 e2 e3 e4 e5

theorem two_pow_e_pos (sp : FSpec) : 0 < 2 ^ sp.e := two_pow_pos _

/-- `bias`, for a float with an `e`-bit exponent: the exponent is
`exponent + bias` modulo `2^e` if the hidden bit is set, and `0` if not. -/
theorem biasConst_enc {s : P.St} (u : UFloat) (hel : u.exponent.length = sp.e)
    (hb : HasBelow.below (P.next s) u) :
    Encodes P s (bias P sp u s) (fun _ => True)
      (fun σ o => o.sign = u.sign ∧ o.NaN = u.NaN ∧ o.infinity = u.infinity ∧
        o.fraction = u.fraction.take sp.f ∧ o.exponent.length = sp.e ∧
        toNat σ o.exponent = if (signBit u.fraction).eval σ then
          (toNat σ u.exponent + sp.bias) % 2 ^ sp.e else 0) := by
  obtain ⟨hsg, hinf, hz, hnan, hfr, hex⟩ := hb
  unfold bias
  have hl : u.exponent.length = (buildConstant (sp.bias : Int) sp.e).length := by
    rw [length_buildConstant, hel]
  have hadd : Encodes P s (addBias P sp u.exponent s) (fun _ => True)
      (fun σ r => AddSubRel σ u.exponent (buildConstant (sp.bias : Int) sp.e) false r) :=
    addSub_enc P false hl hex (below_buildConstant _ _ _)
  refine Encodes.bind hadd fun l1 b1 => ?_
  have hc : ((signBit u.fraction).not.not).Below (P.next (addBias P sp u.exponent s).2) := by
    have := below_fSignBit (src := u.fraction) hfr
    exact Lit.below_not.mpr (Lit.below_not.mpr (this.mono l1))
  have hL := landAll_gate_enc P _ _ _ hc b1
  have l2 := hL.next_le
  refine hL.post ?_ ?_
  · refine ⟨hsg.mono (by omega), hinf.mono (by omega), trivial, hnan.mono (by omega), ?_,
      hL.below⟩
    exact HasBelow.mono (by omega) (below_take (k := sp.f) hfr)
  · intro σ _ ⟨hlen, hv⟩ ⟨hl2, hv2⟩
    refine ⟨rfl, rfl, rfl, rfl, hlen.trans (hl2.trans hel), ?_⟩
    have hr := toNat_landAll hv
    simp only [Lit.eval_not, Bool.not_not] at hr
    show toNat σ (landAll P (signBit u.fraction).not.not _ _).1 = _
    rw [hr]
    have hbc := toNat_buildConstant_int σ (sp.bias : Int) sp.e
    have hb2 : (sp.bias : Int) % (2 : Int) ^ sp.e = sp.bias := by
      apply Int.emod_eq_of_lt (by omega)
      have := bias_lt sp
      have h4 := two_pow_e sp
      have h5 : ((2 ^ sp.e : Nat) : Int) = (2 : Int) ^ sp.e := by push_cast; rfl
      rw [← h5]; exact_mod_cast (by omega : sp.bias < 2 ^ sp.e)
    rw [hb2] at hbc
    simp only [Bool.false_eq_true, ite_false, hel] at hv2
    have : toNat σ (addBias P sp u.exponent s).1 = (toNat σ u.exponent + sp.bias) % 2 ^ sp.e := by
      have h6 : ((toNat σ (addBias P sp u.exponent s).1 : Nat) : Int) =
          (((toNat σ u.exponent + sp.bias) % 2 ^ sp.e : Nat) : Int) := by
        push_cast
        rw [hv2, hbc]
      exact_mod_cast h6
    rw [this]

theorem landAll_length_u (c : Lit) : ∀ (xs : Bv) (s : P.St), (landAll P c xs s).1.length = xs.length
  | [], _ => rfl
  | x :: xs, s => by simp [landAll, landAll_length_u c xs]

theorem addBias_length {expo : Bv} (hl : expo.length = sp.e) (s : P.St) :
    (addBias P sp expo s).1.length = sp.e := by
  unfold addBias add
  rw [addSub_length P _ _ false s (by rw [length_buildConstant, hl]), hl]

theorem toNat_buildConstant_nat_u (σ : Asg) (n w : Nat) :
    toNat σ (buildConstant (n : Int) w) = n % 2 ^ w := by
  have := toNat_buildConstant_int σ (n : Int) w
  have h2 : ((n % 2 ^ w : Nat) : Int) = (n : Int) % (2 : Int) ^ w := by push_cast; rfl
  rw [← h2] at this
  exact_mod_cast this

theorem hidden_eval (σ : Asg) (n f : Nat) :
    (signBit (buildConstant (n : Int) (f + 1))).eval σ = decide (2 ^ f ≤ n % 2 ^ (f + 1)) := by
  have hne : buildConstant (n : Int) (f + 1) ≠ [] := by
    intro h
    have := length_buildConstant (n : Int) (f + 1)
    rw [h] at this; simp at this
  obtain ⟨L, m, h⟩ := concat_of_ne_nil hne
  have hL : L.length = f := by
    have := length_buildConstant (n : Int) (f + 1)
    rw [h] at this; simpa using this
  have hv := toNat_buildConstant_nat_u σ n (f + 1)
  rw [h, signBit_concat]
  rw [h] at hv
  have := msb_iff (bits σ L) (m.eval σ)
  rw [length_bits, hL] at this
  have h3 : val (bits σ L ++ [m.eval σ]) = n % 2 ^ (f + 1) := by
    rw [← hv]; simp [toNat, bits]
  rw [h3] at this
  by_cases hm : m.eval σ = true
  · rw [hm]; simp; exact this.mp hm
  · have hm' : m.eval σ = false := by simpa using hm
    rw [hm']; simp
    by_cases hc : n % 2 ^ (f + 1) < 2 ^ f
    · exact hc
    · exact absurd (this.mpr (by omega)) hm

/-- `build_constant` of a finite `ieee_float_valuet`. -/
theorem buildConstantF_enc {s : P.St} (c : IeeeConst) (hN : c.NaN = false)
    (hI : c.infinity = false) :
    Encodes P s (buildConstantF P sp c s) (fun _ => True)
      (fun σ r => r.length = sp.width ∧
        toNat σ r = c.fraction % 2 ^ sp.f +
          2 ^ sp.f * (if 2 ^ sp.f ≤ c.fraction % 2 ^ (sp.f + 1) then
            ((c.exponent + sp.bias) % (2 : Int) ^ sp.e).toNat else 0) +
          2 ^ (sp.f + sp.e) * c.sign.toNat) := by
  unfold buildConstantF
  have hel : (constUnpacked sp c).exponent.length = sp.e := length_buildConstant _ _
  refine Encodes.bind (biasConst_enc P sp (constUnpacked sp c) hel
    ⟨trivial, trivial, trivial, trivial, below_buildConstant _ _ _, below_buildConstant _ _ _⟩)
    fun l1 b1 => ?_
  have hN' : ((bias P sp (constUnpacked sp c) s).1).NaN = Lit.const false := by
    simp [bias, constUnpacked, hN]
  have hI' : ((bias P sp (constUnpacked sp c) s).1).infinity = Lit.const false := by
    simp [bias, constUnpacked, hI]
  have hfl : sp.f ≤ ((bias P sp (constUnpacked sp c) s).1).fraction.length := by
    simp [bias, constUnpacked, length_buildConstant]
  have hel2 : sp.e ≤ ((bias P sp (constUnpacked sp c) s).1).exponent.length := by
    simp only [bias]
    rw [landAll_length_u, addBias_length P sp hel]
    exact Nat.le_refl _
  refine (pack_finite_enc P sp _ hN' hI' hfl hel2 b1).mono ?_
  intro σ _ ⟨hlen, hv⟩ ⟨hs1, _, _, hfrac, hlen2, hexv⟩
  refine ⟨hlen, ?_⟩
  rw [hv]
  have hu : toNat σ (constUnpacked sp c).exponent = (c.exponent % (2 : Int) ^ sp.e).toNat := by
    have := toNat_buildConstant_int σ c.exponent sp.e
    have h0 : 0 ≤ c.exponent % (2 : Int) ^ sp.e := Int.emod_nonneg _ (by exact_mod_cast Nat.pos_iff_ne_zero.mp (two_pow_pos sp.e))
    simp only [constUnpacked]
    omega
  have h1 : toNat σ (List.take sp.f (bias P sp (constUnpacked sp c) s).fst.fraction) =
      c.fraction % 2 ^ sp.f := by
    rw [hfrac, List.take_take, Nat.min_self, toNat_take]
    show toNat σ (buildConstant (c.fraction : Int) (sp.f + 1)) % 2 ^ sp.f = _
    rw [toNat_buildConstant_nat_u, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ _))]
  have h2 : List.take sp.e (bias P sp (constUnpacked sp c) s).fst.exponent =
      (bias P sp (constUnpacked sp c) s).fst.exponent := List.take_of_length_le (by omega)
  have hhid : (signBit (constUnpacked sp c).fraction).eval σ =
      decide (2 ^ sp.f ≤ c.fraction % 2 ^ (sp.f + 1)) := hidden_eval σ c.fraction sp.f
  rw [h1, h2, hexv, hhid, hs1]
  show _ + 2 ^ sp.f * _ + 2 ^ (sp.f + sp.e) * (Lit.eval σ (Lit.const c.sign)).toNat = _
  simp only [Lit.eval_const]
  by_cases hh : 2 ^ sp.f ≤ c.fraction % 2 ^ (sp.f + 1)
  · simp only [hh, decide_true, ite_true]
    have hu2 : ((toNat σ (constUnpacked sp c).exponent + sp.bias) % 2 ^ sp.e : Nat) =
        ((c.exponent + sp.bias) % (2 : Int) ^ sp.e).toNat := by
      have hnn : 0 ≤ (c.exponent + sp.bias) % (2 : Int) ^ sp.e :=
        Int.emod_nonneg _ (by exact_mod_cast Nat.pos_iff_ne_zero.mp (two_pow_pos sp.e))
      have h3 := toNat_buildConstant_int σ c.exponent sp.e
      have h4 : (((toNat σ (constUnpacked sp c).exponent + sp.bias) % 2 ^ sp.e : Nat) : Int) =
          (c.exponent + sp.bias) % (2 : Int) ^ sp.e := by
        push_cast
        show ((toNat σ (buildConstant c.exponent sp.e) : Int) + sp.bias) % _ = _
        rw [h3, Int.add_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _), ← Int.add_emod]
      omega
    rw [hu2]
  · simp only [hh, decide_false, Bool.false_eq_true, ite_false]

theorem lorAll_length_u (c : Lit) : ∀ (xs : Bv) (s : P.St), (lorAll P c xs s).1.length = xs.length
  | [], _ => rfl
  | x :: xs, s => by simp [lorAll, lorAll_length_u c xs]

/-- `build_constant` returns a pattern of `width` bits. -/
theorem length_buildConstantF (c : IeeeConst) (s : P.St) :
    (buildConstantF P sp c s).1.length = sp.width := by
  have hf := sp.hf
  have hel := addBias_length P sp (expo := buildConstant c.exponent sp.e)
    (length_buildConstant _ _)
  unfold buildConstantF pack bias
  simp [constUnpacked, lorAll_length_u, landAll_length_u, hel, length_buildConstant, FSpec.width]
  omega

end Floatbv
