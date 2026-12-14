/-
Module: `add_sub`, from the aligned sum to the exact sum

`addFinX` is the exact sum of two finite unpacked operands, `±F1 * 2^(E1-f)
± F2 * 2^(E2-f)`, as an `XVal`.  `addSub_value` says that what the circuit
computes (the aligned sum `addSubVA` of the larger operand and the smaller
one shifted with a sticky bit, with the sign `sb xor sign(V)`) rounds like
`addFinX`, for every mode, when the shift distance was not truncated below
`f + 3` (`limit_distance`, finding G3 in `AUDIT.md`).
-/

import Floatbv.Proof.AddSubFlags
import Floatbv.Spec.AddSub

namespace Floatbv

open Flattening

/-- The exact sum of two finite unpacked operands `(-1)^s * F * 2^(E - f)`. -/
def addFinX (sp : FSpec) (rm : RM) (s1 s2 : Bool) (F1 F2 : Nat) (E1 E2 : Int) : XVal :=
  let m := min E1 E2
  let S : Int := FVal.signedMag s1 F1 * 2 ^ (E1 - m).toNat + FVal.signedMag s2 F2 * 2 ^ (E2 - m).toNat
  if S = 0 then .fin (addZeroSign rm s1 s2) 0 (m - sp.f)
  else .fin (decide (S < 0)) S.natAbs (m - sp.f)

theorem addSub_value (sp : FSpec) (rm : RM) (s1 s2 : Bool) (F1 F2 : Nat) (E1 E2 : Int) (nb : Nat)
    (hF1 : F1 < 2 ^ (sp.f + 1)) (hF2 : F2 < 2 ^ (sp.f + 1))
    (hE1 : 1 - (sp.bias : Int) ≤ E1) (hE2 : 1 - (sp.bias : Int) ≤ E2)
    (hh1 : 1 - (sp.bias : Int) < E1 → 2 ^ sp.f ≤ F1)
    (hh2 : 1 - (sp.bias : Int) < E2 → 2 ^ sp.f ≤ F2)
    (hlim : sp.f + 3 < 2 ^ nb ∨ (E1 - E2).natAbs < 2 ^ nb) :
    let sb := if E1 < E2 then s2 else s1
    let Fb := if E1 < E2 then F2 else F1
    let Fs := if E1 < E2 then F1 else F2
    let Eb := max E1 E2
    let d := (E1 - E2).natAbs
    let dl := if d < 2 ^ nb then d else 2 ^ nb - 1
    let V := addSubVA (xor s1 s2) Fb (addSubShift (8 * Fs) dl)
    (V = 0 → addFinX sp rm s1 s2 F1 F2 E1 E2 = .fin (addZeroSign rm s1 s2) 0 (min E1 E2 - sp.f)) ∧
    (V ≠ 0 → roundValCpp sp rm (XVal.fin (xor sb (decide (V < 0))) V.natAbs (Eb - sp.f - 3)) =
      roundValCpp sp rm (addFinX sp rm s1 s2 F1 F2 E1 E2)) := by
  intro sb Fb Fs Eb d dl V
  have hdl : dl = d ∨ (dl < d ∧ sp.f + 3 ≤ dl) := by
    by_cases h : d < 2 ^ nb
    · left; simp only [dl, ite_pos' h]
    · right
      have hn : 0 < 2 ^ nb := Nat.two_pow_pos nb
      simp only [dl, ite_neg' h]
      rcases hlim with h1 | h1
      · omega
      · exact absurd h1 h
  have hbig : 0 < d → 2 ^ sp.f ≤ Fb := by
    intro hd
    by_cases h : E1 < E2
    · simp only [Fb, ite_pos' h]; exact hh2 (by simp only [d] at hd; omega)
    · simp only [Fb, ite_neg' h]; exact hh1 (by simp only [d] at hd; omega)
  have hFb : Fb < 2 ^ (sp.f + 1) := by
    by_cases h : E1 < E2
    · simp only [Fb, ite_pos' h]; exact hF2
    · simp only [Fb, ite_neg' h]; exact hF1
  have hFs : Fs < 2 ^ (sp.f + 1) := by
    by_cases h : E1 < E2
    · simp only [Fs, ite_pos' h]; exact hF1
    · simp only [Fs, ite_neg' h]; exact hF2
  obtain ⟨hz, hn, hr⟩ := addSub_round_aligned sp rm (xor s1 s2) Fb Fs d dl (Eb - sp.f - 3) hFb hFs hbig hdl
  -- the exact sum, in units of `2^(min E1 E2 - f)`, against the circuit's `Vt`
  have hS : 8 * (FVal.signedMag s1 F1 * 2 ^ (E1 - min E1 E2).toNat +
      FVal.signedMag s2 F2 * 2 ^ (E2 - min E1 E2).toNat) =
      (if sb then -addSubVt (xor s1 s2) Fb Fs d else addSubVt (xor s1 s2) Fb Fs d) := by
    unfold addSubVt FVal.signedMag
    by_cases hlt : E1 < E2
    · have e1 : (E1 - min E1 E2).toNat = 0 := by omega
      have e2 : (E2 - min E1 E2).toNat = d := by simp only [d]; omega
      rw [e1, e2]
      simp only [sb, Fb, Fs, ite_pos' hlt]
      cases s1 <;> cases s2 <;> simp [Int.mul_assoc, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg] <;> omega
    · have e1 : (E1 - min E1 E2).toNat = d := by simp only [d]; omega
      have e2 : (E2 - min E1 E2).toNat = 0 := by omega
      rw [e1, e2]
      simp only [sb, Fb, Fs, ite_neg' hlt]
      cases s1 <;> cases s2 <;> simp [Int.mul_assoc, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg] <;> omega
  unfold addFinX
  simp only []
  generalize FVal.signedMag s1 F1 * 2 ^ (E1 - min E1 E2).toNat +
      FVal.signedMag s2 F2 * 2 ^ (E2 - min E1 E2).toNat = S at hS ⊢
  have hX : Eb - sp.f - 3 - d = min E1 E2 - sp.f - 3 := by simp only [Eb, d]; omega
  generalize addSubVt (xor s1 s2) Fb Fs d = Vt at *
  have hV : V = addSubVA (xor s1 s2) Fb (addSubShift (8 * Fs) dl) := rfl
  rw [hV]
  generalize addSubVA (xor s1 s2) Fb (addSubShift (8 * Fs) dl) = VA at *
  have hS' : 8 * S = Vt ∨ 8 * S = -Vt := by
    by_cases hsb : sb = true
    · rw [ite_pos' hsb] at hS; right; exact hS
    · rw [ite_neg' hsb] at hS; left; exact hS
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have : S = 0 := by
      have := hz.mp h0; omega
    rw [ite_pos' this]
  · have hVt : Vt ≠ 0 := fun h => h0 (hz.mpr h)
    have hS0 : S ≠ 0 := by omega
    rw [ite_neg' hS0, hr (xor sb (decide (VA < 0))) h0]
    have hsg : xor sb (decide (VA < 0)) = decide (S < 0) := by
      have hn' := hn
      by_cases hsb : sb = true
      · rw [ite_pos' hsb] at hS
        simp only [hsb, Bool.true_xor, decide_not]
        by_cases hv : VA < 0
        · have : Vt < 0 := hn.mp hv
          simp only [hv, decide_true, Bool.not_true]
          have : ¬ S < 0 := by omega
          simp [this]
        · have : ¬ Vt < 0 := fun h => hv (hn.mpr h)
          simp only [hv, decide_false, Bool.not_false]
          have : S < 0 := by omega
          simp [this]
      · rw [ite_neg' hsb] at hS
        have hsb' : sb = false := by simpa using hsb
        simp only [hsb', Bool.false_xor]
        by_cases hv : VA < 0
        · have : Vt < 0 := hn.mp hv
          have : S < 0 := by omega
          simp [hv, this]
        · have : ¬ Vt < 0 := fun h => hv (hn.mpr h)
          have : ¬ S < 0 := by omega
          simp [hv, this]
    rw [hsg]
    have hm : Vt.natAbs = S.natAbs * 2 ^ 3 := by omega
    rw [hm, hX]
    exact roundValCpp_scale sp rm _ S.natAbs 3 (min E1 E2 - sp.f)

end Floatbv
