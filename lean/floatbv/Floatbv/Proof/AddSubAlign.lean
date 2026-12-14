/-
Module: `add_sub`, the alignment stage

`addSub_limitDistance_enc`: `limit_distance` is `min(dist, 2^nb - 1)`, for
`nb = address_bits(limit)` and a distance of at least `nb` bits.
`addSub_align_enc`: the exponent difference, the swap and the limited
distance of `addSubAlign` are what the arithmetic expects.
-/

import Floatbv.Impl.AddSub
import Floatbv.Proof.Pack
import Floatbv.Proof.ToInteger
import Floatbv.Proof.Unpack
import Floatbv.Proof.Lengths

namespace Floatbv

open Flattening

variable (P : PropIface)

theorem addSub_toNat_take_drop (σ : Asg) (bv : Bv) (nb : Nat) :
    toNat σ bv = toNat σ (bv.take nb) + 2 ^ (bv.take nb).length * toNat σ (bv.drop nb) := by
  have := toNat_append σ (bv.take nb) (bv.drop nb)
  rw [List.take_append_drop] at this
  exact this

theorem addSub_limitDistance_enc {s : P.St} {dist : Bv} (limit : Nat)
    (hnb : addressBits limit ≤ dist.length) (hb : HasBelow.below (P.next s) dist) :
    Encodes P s (limitDistance P dist limit s) (fun _ => True)
      (fun σ r => r.length = addressBits limit ∧
        toNat σ r = if toNat σ dist < 2 ^ addressBits limit then toNat σ dist
          else 2 ^ addressBits limit - 1) := by
  unfold limitDistance
  simp only []
  refine Encodes.bind (P.lorL_enc (below_drop' hb (addressBits limit))) fun l1 b1 => ?_
  refine (lorAll_enc P _ _ _ b1 (Bv.below_mono l1 (below_take' hb (addressBits limit)))).mono ?_
  intro σ _ ⟨hl, hv⟩ hor
  have hlt : (dist.take (addressBits limit)).length = addressBits limit := by
    simp; omega
  refine ⟨by rw [hl, hlt], ?_⟩
  have hs := addSub_toNat_take_drop σ dist (addressBits limit)
  rw [hlt] at hs
  have hz := toNat_eq_zero_iff σ (dist.drop (addressBits limit))
  have htl := toNat_lt σ (dist.take (addressBits limit))
  rw [hlt] at htl
  have : toNat σ (lorAll P (P.lorL (dist.drop (addressBits limit)) s).1
      (dist.take (addressBits limit)) (P.lorL (dist.drop (addressBits limit)) s).2).1 =
      val ((bits σ (dist.take (addressBits limit))).map
        (fun b => b || (P.lorL (dist.drop (addressBits limit)) s).1.eval σ)) := by
    unfold toNat; rw [hv]
  rw [this, val_map_or]
  simp only [length_bits, hlt, hor]
  have hp := Nat.two_pow_pos (addressBits limit)
  by_cases hd : (dist.drop (addressBits limit)).any (Lit.eval σ) = true
  · have hn : toNat σ (dist.drop (addressBits limit)) ≠ 0 := by
      intro h; rw [hz] at h; simp [h] at hd
    have : 2 ^ addressBits limit ≤ toNat σ dist := by
      have : 2 ^ addressBits limit * 1 ≤ 2 ^ addressBits limit * toNat σ (dist.drop (addressBits limit)) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    simp [hd, ite_neg' (by omega : ¬ toNat σ dist < 2 ^ addressBits limit)]
  · have hn : toNat σ (dist.drop (addressBits limit)) = 0 := by
      rw [hz]; simpa using hd
    simp only [hd, Bool.false_eq_true, ite_false]
    rw [ite_pos' (by rw [hs, hn]; omega)]
    rw [hs, hn]; simp [toNat]

theorem addSub_subtractExponents_enc {s : P.St} {u1 u2 : UFloat} (n : Nat)
    (hn : 1 ≤ n) (h1 : u1.exponent.length = n) (h2 : u2.exponent.length = n)
    (hb1 : HasBelow.below (P.next s) u1.exponent) (hb2 : HasBelow.below (P.next s) u2.exponent) :
    Encodes P s (subtractExponents P u1 u2 s) (fun _ => True)
      (fun σ r => r.length = n + 1 ∧ toInt σ r = toInt σ u1.exponent - toInt σ u2.exponent) := by
  unfold subtractExponents
  have e1 : (signExt u1.exponent (u1.exponent.length + 1)).length = n + 1 := by
    unfold signExt; rw [length_extension _ _ _ (by omega)]; omega
  have e2 : (signExt u2.exponent (u2.exponent.length + 1)).length = n + 1 := by
    unfold signExt; rw [length_extension _ _ _ (by omega)]; omega
  have hne1 : u1.exponent ≠ [] := by intro h; rw [h] at h1; simp at h1; omega
  have hne2 : u2.exponent ≠ [] := by intro h; rw [h] at h2; simp at h2; omega
  have h := addSub_enc P true (a := signExt u1.exponent (u1.exponent.length + 1))
    (b := signExt u2.exponent (u2.exponent.length + 1)) (by rw [e1, e2])
    (below_extension hb1 _ _) (below_extension hb2 _ _)
  refine h.mono ?_
  intro σ _ ⟨hl, hv⟩
  have t1 := toInt_signExt σ u1.exponent hne1 (u1.exponent.length + 1) (by omega)
  have t2 := toInt_signExt σ u2.exponent hne2 (u2.exponent.length + 1) (by omega)
  have m1 := toInt_emod σ (signExt u1.exponent (u1.exponent.length + 1))
  have m2 := toInt_emod σ (signExt u2.exponent (u2.exponent.length + 1))
  have r1 := toInt_range σ u1.exponent hne1
  have r2 := toInt_range σ u2.exponent hne2
  rw [h1] at r1; rw [h2] at r2
  simp only [ite_true] at hv
  generalize signExt u1.exponent (u1.exponent.length + 1) = A at *
  generalize signExt u2.exponent (u2.exponent.length + 1) = B at *
  generalize (Flattening.addSub P A B true s).1 = R at *
  rw [e1] at m1 hv hl
  rw [e2] at m2
  refine ⟨by rw [hl], ?_⟩
  have hp : (2 : Int) ^ (n - 1) * 2 = 2 ^ n := by
    rw [← Int.pow_succ]; congr 1; omega
  have hp2 : (2 : Int) ^ n * 2 = 2 ^ (n + 1) := by rw [← Int.pow_succ]
  refine toInt_of_emod σ R n (by rw [hl]) _ ?_ ?_ ?_
  · rw [hv, ← Int.sub_eq_add_neg, Int.sub_emod, ← m1, ← m2, t1, t2, Int.sub_emod]
  · omega
  · omega

theorem addSub_absoluteValue_enc {s : P.St} {a : Bv} (hne : a ≠ [])
    (hb : HasBelow.below (P.next s) a) :
    Encodes P s (absoluteValue P a s) (fun _ => True)
      (fun σ r => r.length = a.length ∧ toNat σ r = (toInt σ a).natAbs) := by
  obtain ⟨L, m, rfl⟩ := concat_of_ne_nil hne
  exact (absoluteValue_enc P hb).mono fun σ _ h => ⟨by simpa using h.1, h.2⟩

theorem addSub_absoluteValue_length (a : Bv) (s : P.St) :
    (absoluteValue P a s).1.length = a.length := by
  unfold absoluteValue condNegate
  rw [select_length P _ _ _ _ (negate_length P a s)]
  exact negate_length P a s

theorem addSub_limitDistance_length (dist : Bv) (limit : Nat) (s : P.St)
    (h : addressBits limit ≤ dist.length) :
    (limitDistance P dist limit s).1.length = addressBits limit := by
  unfold limitDistance
  rw [lorAll_length]
  simp; omega

theorem addSub_select_toInt {σ : Asg} {c : Lit} {a b r : Bv}
    (h : bits σ r = if c.eval σ then bits σ a else bits σ b) :
    toInt σ r = if c.eval σ then toInt σ a else toInt σ b := by
  simp only [toInt, h]; split <;> rfl

/-- The alignment stage. -/
theorem addSub_align_enc (sp : FSpec) {s : P.St} {u1 u2 : UFloat}
    (hu1 : HasBelow.below (P.next s) u1) (hu2 : HasBelow.below (P.next s) u2)
    (hf1 : u1.fraction.length = sp.f + 1) (hf2 : u2.fraction.length = sp.f + 1)
    (he1 : u1.exponent.length = sp.e) (he2 : u2.exponent.length = sp.e)
    (hnb : addressBits (sp.f + 3) ≤ sp.e + 1) :
    Encodes P s (addSubAlign P sp u1 u2 s) (fun _ => True)
      (fun σ r => r.1.eval σ = decide (toInt σ u1.exponent < toInt σ u2.exponent) ∧
        r.2.1.length = sp.e ∧ toInt σ r.2.1 = max (toInt σ u1.exponent) (toInt σ u2.exponent) ∧
        r.2.2.1.length = sp.f + 1 ∧ toNat σ r.2.2.1 =
          (if toInt σ u1.exponent < toInt σ u2.exponent then toNat σ u2.fraction
            else toNat σ u1.fraction) ∧
        r.2.2.2.1.length = sp.f + 1 ∧ toNat σ r.2.2.2.1 =
          (if toInt σ u1.exponent < toInt σ u2.exponent then toNat σ u1.fraction
            else toNat σ u2.fraction) ∧
        r.2.2.2.2.length = addressBits (sp.f + 3) ∧
        toNat σ r.2.2.2.2 = (if (toInt σ u1.exponent - toInt σ u2.exponent).natAbs <
            2 ^ addressBits (sp.f + 3) then (toInt σ u1.exponent - toInt σ u2.exponent).natAbs
          else 2 ^ addressBits (sp.f + 3) - 1)) := by
  have hne1 : u1.exponent ≠ [] := by intro h; rw [h] at he1; simp at he1; have := sp.he; omega
  have hne2 : u2.exponent ≠ [] := by intro h; rw [h] at he2; simp at he2; have := sp.he; omega
  unfold addSubAlign
  simp only []
  refine Encodes.bind (addSub_subtractExponents_enc P (u1 := u1) (u2 := u2) sp.e (by have := sp.he; omega)
    he1 he2 hu1.2.2.2.2.2 hu2.2.2.2.2.2) fun l1 b1 => ?_
  have hdl : (subtractExponents P u1 u2 s).1.length = sp.e + 1 := by
    unfold subtractExponents
    have e1 : (signExt u1.exponent (u1.exponent.length + 1)).length = sp.e + 1 := by
      unfold signExt; rw [length_extension _ _ _ (by omega)]; omega
    have e2 : (signExt u2.exponent (u2.exponent.length + 1)).length = sp.e + 1 := by
      unfold signExt; rw [length_extension _ _ _ (by omega)]; omega
    have := addSub_length P (signExt u1.exponent (u1.exponent.length + 1))
      (signExt u2.exponent (u2.exponent.length + 1)) true s (by rw [e1, e2])
    show (Flattening.addSub P _ _ true s).1.length = _
    rw [this, e1]
  have hdne : (subtractExponents P u1 u2 s).1 ≠ [] := by
    intro h; rw [h] at hdl; simp at hdl
  have hsb := below_signBit b1
  refine Encodes.bind (select_enc P _ u2.exponent u1.exponent _ (by rw [he1, he2])
    (Lit.Below.mono (by omega) hsb) (Bv.below_mono (by omega) hu2.2.2.2.2.2)
    (Bv.below_mono (by omega) hu1.2.2.2.2.2)) fun l2 b2 => ?_
  refine Encodes.bind (select_enc P _ u2.fraction u1.fraction _ (by rw [hf1, hf2])
    (Lit.Below.mono (by omega) hsb) (Bv.below_mono (by omega) hu2.2.2.2.2.1)
    (Bv.below_mono (by omega) hu1.2.2.2.2.1)) fun l3 b3 => ?_
  refine Encodes.bind (select_enc P _ u1.fraction u2.fraction _ (by rw [hf1, hf2])
    (Lit.Below.mono (by omega) hsb) (Bv.below_mono (by omega) hu1.2.2.2.2.1)
    (Bv.below_mono (by omega) hu2.2.2.2.2.1)) fun l4 b4 => ?_
  refine Encodes.bind (addSub_absoluteValue_enc P hdne (Bv.below_mono (by omega) b1)) fun l5 b5 => ?_
  have hadl : ∀ st, (absoluteValue P (subtractExponents P u1 u2 s).1 st).1.length = sp.e + 1 :=
    fun st => by rw [addSub_absoluteValue_length, hdl]
  refine Encodes.bind (addSub_limitDistance_enc P (sp.f + 3) (by rw [hadl]; exact hnb)
    b5) fun l6 b6 => ?_
  refine Encodes.pure ⟨Lit.Below.mono (by omega) hsb, Bv.below_mono (by omega) b2,
    Bv.below_mono (by omega) b3, Bv.below_mono (by omega) b4, b6⟩ ?_
  intro σ ⟨hl6, hv6⟩ ⟨hl5, hv5⟩ ⟨hl4, hv4⟩ ⟨hl3, hv3⟩ ⟨hl2, hv2⟩ ⟨hl1, hv1⟩
  clear l1 l2 l3 l4 l5 l6 b1 b2 b3 b4 b5 b6 hsb
  generalize (subtractExponents P u1 u2 s).1 = D at *
  generalize (subtractExponents P u1 u2 s).2 = st1 at *
  have hsg := eval_signBit_iff σ D hdne
  rw [hv1] at hsg
  have hlt : decide (toInt σ u1.exponent - toInt σ u2.exponent < 0) =
      decide (toInt σ u1.exponent < toInt σ u2.exponent) := by
    simp only [decide_eq_decide]; omega
  rw [hlt] at hsg
  generalize (signBit D) = c at *
  generalize (select P c u2.exponent u1.exponent st1).1 = be at *
  generalize (select P c u2.fraction u1.fraction _).1 = n1 at *
  generalize (select P c u1.fraction u2.fraction _).1 = n2 at *
  generalize (absoluteValue P D _).1 = ab at *
  generalize (limitDistance P ab (sp.f + 3) _).1 = lm at *
  have hc : c.eval σ = true ↔ toInt σ u1.exponent < toInt σ u2.exponent := by
    rw [hsg]; simp
  simp only [] at *
  refine ⟨hsg, by rw [hl2, he2], ?_, by rw [hl3, hf2], ?_, by rw [hl4, hf1], ?_, hl6, ?_⟩
  · rw [addSub_select_toInt hv2]
    by_cases h : c.eval σ = true
    · rw [ite_pos' h]; have := hc.mp h; omega
    · rw [ite_neg' h]; have : ¬ (toInt σ u1.exponent < toInt σ u2.exponent) := fun x => h (hc.mpr x); omega
  · rw [select_toNat hv3]
    by_cases h : c.eval σ = true
    · rw [ite_pos' h, ite_pos' (hc.mp h)]
    · rw [ite_neg' h, ite_neg' (fun x => h (hc.mpr x))]
  · rw [select_toNat hv4]
    by_cases h : c.eval σ = true
    · rw [ite_pos' h, ite_pos' (hc.mp h)]
    · rw [ite_neg' h, ite_neg' (fun x => h (hc.mpr x))]
  · rw [hv6, hv5, hv1]

end Floatbv
