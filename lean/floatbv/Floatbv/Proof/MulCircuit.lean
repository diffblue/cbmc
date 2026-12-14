/-
Module: Circuit-level helpers shared by the proofs of `mul` and `div`

`roundAndPack_enc` with every case folded into `roundValCpp (ufVal …)`, the
two's-complement value of the exponent arithmetic, and the width facts the
rounder's preconditions need.
-/

import Floatbv.Impl.Mul
import Floatbv.Proof.MulMath
import Floatbv.Proof.RoundAndPack
import Floatbv.Proof.Unpack

namespace Floatbv

open Flattening

variable (P : PropIface)

/-- `round_and_pack`, with the NaN, infinity and finite cases folded into
`roundValCpp` of the exact value.  The exponent has to be wide enough
(`ExpWide`) for the model at hand. -/
theorem muldiv_rap_enc (sp : FSpec) {s : P.St} {mb : ModeBits} {u : UFloat}
    (hmb : mb.Below (P.next s)) (hu : HasBelow.below (P.next s) u)
    (hfr0 : u.fraction ≠ []) (hex0 : u.exponent ≠ []) (hsz : SizeOK sp u) :
    Encodes P s (roundAndPack P sp mb u s) (fun _ => True)
      (fun σ r => r.length = sp.width ∧ ∀ rm, mb.Denotes σ rm → ExpWide sp u σ →
        decodeBv sp σ r = roundValCpp sp rm (ufVal σ u)) := by
  refine (roundAndPack_enc P sp hmb hu hfr0 hex0 hsz).mono ?_
  intro σ _ ⟨h1, h2, h3, h4⟩
  refine ⟨h1, fun rm hD hw => ?_⟩
  cases hn : u.NaN.eval σ
  · cases hi : u.infinity.eval σ
    · exact h4 rm hD hn hi hw
    · rw [h3 hn hi, ufVal_inf σ u hn hi]; rfl
  · rw [h2 hn, ufVal_nan σ u hn]; rfl

/-- The two's-complement value of a modular sum that does not wrap. -/
theorem muldiv_toInt_add (σ : Asg) {a b r : Bv} (hne : a ≠ []) (hl : a.length = b.length)
    (hr : AddSubRel σ a b false r)
    (hlo : -(2 : Int) ^ (a.length - 1) ≤ toInt σ a + toInt σ b)
    (hhi : toInt σ a + toInt σ b < (2 : Int) ^ (a.length - 1)) :
    toInt σ r = toInt σ a + toInt σ b := by
  obtain ⟨hrl, hrv⟩ := hr
  have hrne : r ≠ [] := by
    intro h; rw [h] at hrl; exact hne (List.length_eq_zero_iff.mp (by simpa using hrl.symm))
  have ha := toInt_emod σ a
  have hb := toInt_emod σ b
  rw [← hl] at hb
  refine toInt_eq_of_emod σ r _ hrne (by rw [hrl]; exact hlo) (by rw [hrl]; exact hhi) ?_
  rw [hrl, hrv]
  simp only [Bool.false_eq_true, ite_false]
  rw [Int.add_emod (toInt σ a) (toInt σ b), ha, hb]

/-- The two's-complement value of a modular difference that does not wrap. -/
theorem muldiv_toInt_sub (σ : Asg) {a b r : Bv} (hne : a ≠ []) (hl : a.length = b.length)
    (hr : AddSubRel σ a b true r)
    (hlo : -(2 : Int) ^ (a.length - 1) ≤ toInt σ a - toInt σ b)
    (hhi : toInt σ a - toInt σ b < (2 : Int) ^ (a.length - 1)) :
    toInt σ r = toInt σ a - toInt σ b := by
  obtain ⟨hrl, hrv⟩ := hr
  have hrne : r ≠ [] := by
    intro h; rw [h] at hrl; exact hne (List.length_eq_zero_iff.mp (by simpa using hrl.symm))
  have ha := toInt_emod σ a
  have hb := toInt_emod σ b
  rw [← hl] at hb
  refine toInt_eq_of_emod σ r _ hrne (by rw [hrl]; exact hlo) (by rw [hrl]; exact hhi) ?_
  rw [hrl, hrv]
  simp only [ite_true]
  rw [← Int.sub_eq_add_neg, Int.sub_emod (toInt σ a) (toInt σ b), ha, hb]

/-- `prop.lor(bvt{a, b, c, d})`. -/
theorem muldiv_lorL4_enc {s : P.St} {a b c d : Lit} (ha : a.Below (P.next s))
    (hb : b.Below (P.next s)) (hc : c.Below (P.next s)) (hd : d.Below (P.next s)) :
    Encodes P s (P.lorL [a, b, c, d] s) (fun _ => True)
      (fun σ o => o.eval σ = (a.eval σ || (b.eval σ || (c.eval σ || d.eval σ)))) := by
  have hl : HasBelow.below (P.next s) [a, b, c, d] := by
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> assumption
  refine (P.lorL_enc hl).mono ?_
  intro σ _ e
  rw [e]
  simp [List.any]

end Floatbv
