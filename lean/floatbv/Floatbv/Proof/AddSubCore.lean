/-
Module: `add_sub` rounds the exact sum

`addSubCore_enc`: for unpacked operands `u1`, `u2` (the second one with its
sign already flipped for a subtraction) `add_sub` returns the pattern that
`roundValCpp` assigns to the exact sum `uAddX`, in every mode the literals
denote: NaN if an operand is NaN or `inf - inf`, the infinity of an infinite
operand, and otherwise the rounded sum (`addFinX`).  The operands must be
finite-consistent (`AddSubFinOK`) and, for formats with `f + 3 = 2^nb`, the
exponent difference must be below `2^nb` (`AddSubDistOK`; finding G3).
-/

import Floatbv.Proof.AddSubValue

namespace Floatbv

open Flattening

variable (P : PropIface)

/-- The exact result of adding two unpacked operands, as `roundValCpp` sees it. -/
def uAddX (sp : FSpec) (rm : RM) (σ : Asg) (u1 u2 : UFloat) : XVal :=
  if u1.NaN.eval σ || u2.NaN.eval σ then .nan
  else if u1.infinity.eval σ then
    (if u2.infinity.eval σ && (u1.sign.eval σ != u2.sign.eval σ) then .nan
      else .inf (u1.sign.eval σ))
  else if u2.infinity.eval σ then .inf (u2.sign.eval σ)
  else addFinX sp rm (u1.sign.eval σ) (u2.sign.eval σ) (toNat σ u1.fraction) (toNat σ u2.fraction)
    (toInt σ u1.exponent) (toInt σ u2.exponent)

/-- A finite unpacked operand has an exponent of at least `1 - bias`, and a
set hidden bit above it. -/
def AddSubFinOK (sp : FSpec) (σ : Asg) (u : UFloat) : Prop :=
  u.NaN.eval σ = false → u.infinity.eval σ = false →
    1 - (sp.bias : Int) ≤ toInt σ u.exponent ∧
    (1 - (sp.bias : Int) < toInt σ u.exponent → 2 ^ sp.f ≤ toNat σ u.fraction)

/-- Finding G3: `limit_distance` caps the shift at `2^nb - 1`; this is enough
(`f + 3 ≤ 2^nb - 1`) unless `f + 3` is a power of two. -/
def AddSubDistOK (sp : FSpec) (σ : Asg) (u1 u2 : UFloat) : Prop :=
  u1.NaN.eval σ = false → u1.infinity.eval σ = false →
  u2.NaN.eval σ = false → u2.infinity.eval σ = false →
    sp.f + 3 < 2 ^ addressBits (sp.f + 3) ∨
    (toInt σ u1.exponent - toInt σ u2.exponent).natAbs < 2 ^ addressBits (sp.f + 3)

theorem addSub_subtractExponents_length (sp : FSpec) (u1 u2 : UFloat) (s : P.St)
    (he1 : u1.exponent.length = sp.e) (he2 : u2.exponent.length = sp.e) :
    (subtractExponents P u1 u2 s).1.length = sp.e + 1 := by
  unfold subtractExponents
  have e1 : (signExt u1.exponent (u1.exponent.length + 1)).length = sp.e + 1 := by
    unfold signExt; rw [length_extension _ _ _ (by omega)]; omega
  have e2 : (signExt u2.exponent (u2.exponent.length + 1)).length = sp.e + 1 := by
    unfold signExt; rw [length_extension _ _ _ (by omega)]; omega
  have := addSub_length P (signExt u1.exponent (u1.exponent.length + 1))
    (signExt u2.exponent (u2.exponent.length + 1)) true s (by rw [e1, e2])
  show (Flattening.addSub P _ _ true s).1.length = _
  rw [this, e1]

theorem addSubAlign_length (sp : FSpec) (u1 u2 : UFloat) (s : P.St)
    (hf1 : u1.fraction.length = sp.f + 1) (hf2 : u2.fraction.length = sp.f + 1)
    (he1 : u1.exponent.length = sp.e) (he2 : u2.exponent.length = sp.e)
    (hnb : addressBits (sp.f + 3) ≤ sp.e + 1) :
    (addSubAlign P sp u1 u2 s).1.2.1.length = sp.e ∧
    (addSubAlign P sp u1 u2 s).1.2.2.1.length = sp.f + 1 ∧
    (addSubAlign P sp u1 u2 s).1.2.2.2.1.length = sp.f + 1 ∧
    (addSubAlign P sp u1 u2 s).1.2.2.2.2.length = addressBits (sp.f + 3) := by
  unfold addSubAlign
  simp only []
  have hdl := addSub_subtractExponents_length P sp u1 u2 s he1 he2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [select_length P _ _ _ _ (by rw [he1, he2])]; exact he2
  · rw [select_length P _ _ _ _ (by rw [hf1, hf2])]; exact hf2
  · rw [select_length P _ _ _ _ (by rw [hf1, hf2])]; exact hf1
  · apply addSub_limitDistance_length
    rw [addSub_absoluteValue_length, hdl]; exact hnb

theorem addSubShiftStage_length (sp : FSpec) (nf1 nf2 lim : Bv) (s : P.St)
    (hf1 : nf1.length = sp.f + 1) (hf2 : nf2.length = sp.f + 1) :
    (addSubShiftStage P nf1 nf2 lim s).1.1.length = sp.f + 6 ∧
    (addSubShiftStage P nf1 nf2 lim s).1.2.length = sp.f + 6 := by
  unfold addSubShiftStage
  simp only []
  have hp1 : (concatenate (zeros 3) nf1).length = sp.f + 4 := by
    simp [concatenate, zeros, hf1]; try omega
  have hp2 : (concatenate (zeros 3) nf2).length = sp.f + 4 := by
    simp [concatenate, zeros, hf2]; try omega
  have hsl := stickyRightShift_length P (concatenate (zeros 3) nf2) lim s
  refine ⟨?_, ?_⟩
  · unfold zeroExt; rw [length_extension _ _ _ (by omega)]; omega
  · unfold zeroExt
    rw [length_extension _ _ _ (by simp [hsl, hp2])]
    simp [hsl, hp2]

end Floatbv
