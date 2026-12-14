/-
Module: `bias` and `pack`

`bias_enc`: `bias` adds the bias to the exponent (zero for a number without
hidden bit), drops the hidden bit from the fraction.

`pack_enc`: `pack` builds the pattern: NaN is the quiet NaN with fraction 1
and exponent all ones, infinity has a zero fraction and exponent all ones,
and anything else keeps its fraction and exponent.  `decode` of the pattern
is `nan`, `inf sign` or `fin sign (scaledMag f E F)` respectively.
-/

import Floatbv.Proof.Rounder

namespace Floatbv

open Flattening

variable (P : PropIface)

/-! ## `landAll` and `lorAll` -/

theorem landAll_enc (c : Lit) : ∀ (bv : Bv) (s : P.St), c.Below (P.next s) →
    HasBelow.below (P.next s) bv →
    Encodes P s (landAll P c bv s) (fun _ => True)
      (fun σ r => r.length = bv.length ∧
        bits σ r = (bits σ bv).map (fun b => b && c.eval σ))
  | [], s, _, _ => Encodes.pure (a := ([] : Bv)) (Bv.below_nil _) fun σ => by simp
  | x :: xs, s, hc, hx => by
    rw [Bv.below_cons] at hx
    simp only [landAll]
    refine Encodes.bind (P.land_enc hx.1 hc) fun l1 b1 => ?_
    have ih := landAll_enc c xs _ (Lit.Below.mono l1 hc) (Bv.below_mono l1 hx.2)
    refine ih.post (HasBelow.list_cons.mpr ⟨Lit.Below.mono ih.next_le b1, ih.below⟩) ?_
    intro σ _ ⟨hl, hb⟩ hand
    refine ⟨by simp [hl], ?_⟩
    simp only [bits_cons, List.map_cons, hb, hand]

/-- `result[i]=prop.lor(src.exponent[i], infinity_or_NaN)` for each bit. -/
theorem lorAll_enc (c : Lit) : ∀ (bv : Bv) (s : P.St), c.Below (P.next s) →
    HasBelow.below (P.next s) bv →
    Encodes P s (lorAll P c bv s) (fun _ => True)
      (fun σ r => r.length = bv.length ∧
        bits σ r = (bits σ bv).map (fun b => b || c.eval σ))
  | [], s, _, _ => Encodes.pure (a := ([] : Bv)) (Bv.below_nil _) fun σ => by simp
  | x :: xs, s, hc, hx => by
    rw [Bv.below_cons] at hx
    simp only [lorAll]
    refine Encodes.bind (P.lor_enc hx.1 hc) fun l1 b1 => ?_
    have ih := lorAll_enc c xs _ (Lit.Below.mono l1 hc) (Bv.below_mono l1 hx.2)
    refine ih.post (HasBelow.list_cons.mpr ⟨Lit.Below.mono ih.next_le b1, ih.below⟩) ?_
    intro σ _ ⟨hl, hb⟩ hor
    refine ⟨by simp [hl], ?_⟩
    simp only [bits_cons, List.map_cons, hb, hor]

theorem val_map_and (c : Bool) : ∀ bs : List Bool,
    val (bs.map (fun b => b && c)) = if c then val bs else 0
  | [] => by cases c <;> simp
  | b :: bs => by
    have ih := val_map_and c bs
    cases c <;> simp at ih ⊢ <;> simp [ih]

theorem val_map_or (c : Bool) : ∀ bs : List Bool,
    val (bs.map (fun b => b || c)) = if c then 2 ^ bs.length - 1 else val bs
  | [] => by cases c <;> simp
  | b :: bs => by
    have ih := val_map_or c bs
    cases c
    · simp at ih ⊢
    · simp only [List.map_cons, val_cons, Bool.or_true, ite_true, Bool.toNat_true,
        List.length_cons]
      simp at ih ⊢
      have := Nat.two_pow_pos bs.length
      rw [ih, Nat.pow_succ]; omega

/-- `bias`. -/
theorem bias_enc (sp : FSpec) {s : P.St} {u : UFloat} (hu : HasBelow.below (P.next s) u)
    (hex : u.exponent.length = sp.e) (hfr : u.fraction.length = sp.f + 1) :
    Encodes P s (bias P sp u s) (fun _ => True)
      (fun σ out => out.exponent.length = sp.e ∧ out.fraction.length = sp.f ∧
        out.sign = u.sign ∧ out.NaN = u.NaN ∧ out.infinity = u.infinity ∧
        toNat σ out.fraction = toNat σ u.fraction % 2 ^ sp.f ∧
        toNat σ out.exponent = if (signBit u.fraction).eval σ = true then
          (toNat σ u.exponent + sp.bias) % 2 ^ sp.e else 0) := by
  unfold bias addBias add
  simp only []
  have hc := below_buildConstant (P.next s) (sp.bias : Int) sp.e
  have hsb : (signBit u.fraction).Below (P.next s) := below_signBit hu.2.2.2.2.1
  refine Encodes.bind (addSub_enc P false (by rw [length_buildConstant, hex]) hu.2.2.2.2.2 hc)
    fun l1 b1 => ?_
  refine Encodes.bind (landAll_enc P _ _ _ (Lit.below_not.mpr (Lit.below_not.mpr
    (Lit.Below.mono l1 hsb))) b1) fun l2 b2 => ?_
  refine Encodes.pure ⟨Lit.Below.mono (by omega) hu.1, Lit.Below.mono (by omega) hu.2.1,
    show (Lit.const false).Below _ from trivial, Lit.Below.mono (by omega) hu.2.2.2.1,
    Bv.below_mono (by omega) (below_take' hu.2.2.2.2.1 _), b2⟩ ?_
  intro σ ⟨hl2, hb2⟩ ⟨hl1, hv1⟩
  have hbias : toNat σ (buildConstant (sp.bias : Int) sp.e) = sp.bias := by
    have h := toNat_buildConstant_int σ (sp.bias : Int) sp.e
    have hlt : sp.bias < 2 ^ sp.e := by
      have := sp.bias_succ
      have h2 : (2 : Int) ^ (sp.e - 1) < 2 ^ sp.e :=
        by exact_mod_cast Nat.pow_lt_pow_right (by decide) (by have := sp.he; omega)
      have : (sp.bias : Int) < 2 ^ sp.e := by omega
      exact_mod_cast this
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)] at h
    exact_mod_cast h
  simp only [Bool.false_eq_true, ite_false, hbias, hex] at hv1
  refine ⟨hl2.trans (hl1.trans hex), ?_, rfl, rfl, rfl, ?_, ?_⟩
  · simp [hfr]
  · rw [toNat_take]
  · have h1 : toNat σ (landAll P (signBit u.fraction).not.not
        (addSub P u.exponent (buildConstant (sp.bias : Int) sp.e) false s).1
        (addSub P u.exponent (buildConstant (sp.bias : Int) sp.e) false s).2).1 =
        if (signBit u.fraction).eval σ = true then
          toNat σ (addSub P u.exponent (buildConstant (sp.bias : Int) sp.e) false s).1 else 0 := by
      simp only [toNat, hb2, val_map_and, Lit.eval_not, Bool.not_not]
    rw [h1]
    split
    · have : toNat σ (addSub P u.exponent (buildConstant (sp.bias : Int) sp.e) false s).1 =
          (toNat σ u.exponent + sp.bias) % 2 ^ sp.e := by
        have := hv1
        exact_mod_cast this
      exact this
    · rfl

/-! ## `pack` -/

theorem decode_append (sp : FSpec) (σ : Asg) (A B : Bv) (m : Lit) (hA : A.length = sp.f)
    (hB : B.length = sp.e) :
    decodeBv sp σ (A ++ B ++ [m]) =
      if toNat σ B = sp.maxExp then
        (if toNat σ A = 0 then FVal.inf (m.eval σ) else FVal.nan)
      else FVal.fin (m.eval σ) (scaledMag sp.f (toNat σ B) (toNat σ A)) := by
  have h1 : (bits σ A).length = sp.f := by simpa using hA
  have h2 : (bits σ B).length = sp.e := by simpa using hB
  unfold decodeBv decode expField fracField signField
  simp only [bits_append, List.append_assoc, bits_cons, bits_nil]
  rw [List.take_left' h1, List.drop_left' h1, List.take_left' h2]
  have h3 : msb (bits σ A ++ (bits σ B ++ [m.eval σ])) = m.eval σ := by
    have := msb_concat (bits σ A ++ bits σ B) (m.eval σ)
    simpa using this
  rw [h3]
  rfl

/-- `pack`. -/
theorem pack_enc (sp : FSpec) {s : P.St} {u : UFloat} (hu : HasBelow.below (P.next s) u)
    (hf : sp.f ≤ u.fraction.length) (he : sp.e ≤ u.exponent.length) :
    Encodes P s (pack P sp u s) (fun _ => True)
      (fun σ r => r.length = sp.f + sp.e + 1 ∧
        (u.NaN.eval σ = true → decodeBv sp σ r = FVal.nan) ∧
        (u.NaN.eval σ = false → u.infinity.eval σ = true →
          decodeBv sp σ r = FVal.inf (u.sign.eval σ)) ∧
        (u.NaN.eval σ = false → u.infinity.eval σ = false →
          toNat σ u.exponent % 2 ^ sp.e ≠ sp.maxExp →
          decodeBv sp σ r = FVal.fin (u.sign.eval σ)
            (scaledMag sp.f (toNat σ u.exponent % 2 ^ sp.e) (toNat σ u.fraction % 2 ^ sp.f)))) := by
  unfold pack
  simp only []
  refine Encodes.bind (P.lselect_enc hu.2.2.2.1 (show (Lit.const false).Below _ from trivial) hu.1)
    fun l1 b1 => ?_
  refine Encodes.bind (P.lor_enc (Lit.Below.mono l1 hu.2.2.2.1) (Lit.Below.mono l1 hu.2.1))
    fun l2 b2 => ?_
  refine Encodes.bind (landAll_enc P _ _ _ (Lit.below_not.mpr b2)
    (Bv.below_mono (by omega) (below_take' hu.2.2.2.2.1 sp.f))) fun l3 b3 => ?_
  refine Encodes.bind (P.lor_enc (below_headD b3) (Lit.Below.mono (by omega) hu.2.2.2.1))
    fun l4 b4 => ?_
  refine Encodes.bind (lorAll_enc P _ _ _ (Lit.Below.mono (by omega) b2)
    (Bv.below_mono (by omega) (below_take' hu.2.2.2.2.2 sp.e))) fun l5 b5 => ?_
  refine Encodes.pure (Bv.below_append.mpr ⟨Bv.below_append.mpr ⟨?_, b5⟩, ?_⟩) ?_
  · exact HasBelow.list_cons.mpr ⟨Lit.Below.mono l5 b4, fun l hl =>
      Bv.below_mono (by omega) b3 l (List.mem_of_mem_tail hl)⟩
  · intro l hl
    simp only [List.mem_singleton] at hl
    rw [hl]; exact Lit.Below.mono (by omega) b1
  intro σ ⟨hl5, hb5⟩ r4 ⟨hl3, hb3⟩ r2 r1
  clear l1 l2 l3 l4 l5 b1 b2 b3 b4 b5
  generalize P.lselect u.NaN (Lit.const false) u.sign s = sgp at *
  generalize P.lor u.NaN u.infinity sgp.2 = ionp at *
  generalize landAll P ionp.1.not (u.fraction.take sp.f) ionp.2 = frp at *
  generalize P.lor (frp.1.headD (Lit.const false)) u.NaN frp.2 = f0p at *
  generalize lorAll P ionp.1 (u.exponent.take sp.e) f0p.2 = exp at *
  obtain ⟨sg, sgst⟩ := sgp
  obtain ⟨ion, ionst⟩ := ionp
  obtain ⟨fr, frst⟩ := frp
  obtain ⟨f0, f0st⟩ := f0p
  obtain ⟨ex, exst⟩ := exp
  try simp only [] at *
  have hf1 := sp.hf
  have hfl : fr.length = sp.f := by rw [hl3]; simp; omega
  have hel : ex.length = sp.e := by rw [hl5]; simp; omega
  obtain ⟨h, t, rfl⟩ : ∃ h t, fr = h :: t := by
    cases fr with
    | nil => simp at hfl; omega
    | cons h t => exact ⟨h, t, rfl⟩
  simp only [List.tail_cons, List.headD_cons] at *
  have htl : t.length + 1 = sp.f := by simpa using hfl
  have hA : (f0 :: t).length = sp.f := by simpa using htl
  have hdec := decode_append sp σ (f0 :: t) ex sg hA hel
  -- values
  have hvex : toNat σ ex = if ion.eval σ = true then 2 ^ sp.e - 1 else toNat σ u.exponent % 2 ^ sp.e := by
    have h1 : toNat σ ex = if ion.eval σ = true then 2 ^ (bits σ (List.take sp.e u.exponent)).length - 1
        else val (bits σ (List.take sp.e u.exponent)) := by
      rw [toNat, hb5, val_map_or]
    rw [h1]
    have h2 : (bits σ (List.take sp.e u.exponent)).length = sp.e := by simp; omega
    have h3 : val (bits σ (List.take sp.e u.exponent)) = toNat σ u.exponent % 2 ^ sp.e := toNat_take σ _ _
    rw [h2, h3]
  have hvfr : toNat σ (h :: t) = if ion.eval σ = true then 0 else toNat σ u.fraction % 2 ^ sp.f := by
    have h1 : toNat σ (h :: t) = if (ion.not.eval σ) = true then val (bits σ (List.take sp.f u.fraction)) else 0 := by
      rw [toNat, hb3, val_map_and]
    rw [h1, Lit.eval_not]
    have h3 : val (bits σ (List.take sp.f u.fraction)) = toNat σ u.fraction % 2 ^ sp.f := toNat_take σ _ _
    rw [h3]
    cases ion.eval σ <;> simp
  have hbh := Bool.toNat_le_one (h.eval σ)
  rw [toNat_cons] at hvfr
  have hvA : toNat σ (f0 :: t) = (f0.eval σ).toNat + 2 * toNat σ t := toNat_cons σ f0 t
  rw [r2] at hvex hvfr
  refine ⟨by simp [hel]; omega, ?_, ?_, ?_⟩
  · intro hnan
    rw [hdec]
    rw [hnan] at hvex hvfr r4
    simp only [Bool.true_or, Bool.or_true, ite_true] at hvex hvfr r4
    have hv1 : toNat σ ex = sp.maxExp := by rw [hvex]; rfl
    rw [ite_pos' hv1]
    have : toNat σ (f0 :: t) ≠ 0 := by rw [hvA, r4]; simp
    rw [ite_neg' this]
  · intro hnan hinf
    rw [hdec]
    rw [hnan, hinf] at hvex hvfr
    rw [hnan] at r4
    simp only [Bool.or_true, ite_true] at hvex hvfr r4
    have hv1 : toNat σ ex = sp.maxExp := by rw [hvex]; rfl
    have hv2 : toNat σ (f0 :: t) = 0 := by
      rw [hvA]; rw [r4]
      have : h.eval σ = false := by
        cases hh : h.eval σ
        · rfl
        · simp [hh] at hvfr
      simp [this]
      simp [this] at hvfr
      omega
    rw [ite_pos' hv1, ite_pos' hv2]
    rw [hnan] at r1; simp at r1; rw [r1]
  · intro hnan hinf hne
    rw [hdec]
    rw [hnan, hinf] at hvex hvfr
    rw [hnan] at r4
    simp only [Bool.or_false, ite_false, Bool.false_eq_true] at hvex hvfr r4
    have hv1 : ¬ toNat σ ex = sp.maxExp := by rw [hvex]; exact hne
    rw [ite_neg' hv1]
    have hv2 : toNat σ (f0 :: t) = toNat σ u.fraction % 2 ^ sp.f := by
      rw [hvA, r4]; rw [← hvfr]
    rw [hv2, hvex]
    rw [hnan] at r1; simp at r1; rw [r1]

end Floatbv
