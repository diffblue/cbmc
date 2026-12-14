/-
Module: From values to the `List Bool` specification

`../floatbv` states its specification (`decode`, `fracField`, `expField`,
`signField`) on `List Bool`.  The expression-level model works on `BV`
(`Spec/ExprSem.lean`), whose pattern is `BV.bits = natBits w v`.  This
module computes the fields of such a pattern as arithmetic on `v`.
-/

import FloatBv.Spec.ExprSem

namespace FloatBv

open Flattening Floatbv

theorem natBits_take (w n k : Nat) : (natBits w n).take k = natBits (min k w) n := by
  induction w generalizing n k with
  | zero => simp [natBits]
  | succ w ih =>
    cases k with
    | zero => simp [natBits]
    | succ k =>
      simp only [natBits, List.take_succ_cons, ih]
      rw [Nat.succ_min_succ]; rfl

theorem natBits_drop (w n k : Nat) : (natBits w n).drop k = natBits (w - k) (n / 2 ^ k) := by
  induction w generalizing n k with
  | zero => simp [natBits]
  | succ w ih =>
    cases k with
    | zero => simp [natBits]
    | succ k =>
      simp only [natBits, List.drop_succ_cons, ih]
      have : n / 2 ^ (k + 1) = n / 2 / 2 ^ k := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
      rw [this, Nat.add_sub_add_right]

theorem natBits_ne_nil (w n : Nat) (h : 0 < w) : natBits w n ≠ [] := by
  cases w with
  | zero => omega
  | succ w => simp [natBits]

theorem msb_natBits (w n : Nat) : msb (natBits (w + 1) n) = decide (n / 2 ^ w % 2 = 1) := by
  induction w generalizing n with
  | zero =>
    simp only [natBits, msb, Nat.pow_zero, Nat.div_one, List.getLastD_cons, List.getLastD_nil]
    exact Bool.eq_iff_iff.mpr (by simp)
  | succ w ih =>
    have h1 : msb (natBits (w + 2) n) = msb (natBits (w + 1) (n / 2)) := by
      simp only [msb, natBits]
      cases hh : natBits (w + 1) (n / 2) with
      | nil => exact absurd hh (natBits_ne_nil _ _ (by omega))
      | cons x xs => simp [List.getLastD_eq_getLast?, List.getLast?_cons_cons]
    rw [h1, ih, Nat.div_div_eq_div_mul, ← Nat.pow_succ']

variable (sp : FSpec)

theorem fracField_natBits (n : Nat) : fracField sp (natBits sp.width n) = n % 2 ^ sp.f := by
  unfold fracField
  rw [natBits_take, val_natBits]
  have : min sp.f sp.width = sp.f := by unfold FSpec.width; omega
  rw [this]

theorem expField_natBits (n : Nat) :
    expField sp (natBits sp.width n) = n / 2 ^ sp.f % 2 ^ sp.e := by
  unfold expField
  rw [natBits_drop, natBits_take, val_natBits]
  have : min sp.e (sp.width - sp.f) = sp.e := by unfold FSpec.width; omega
  rw [this]

theorem signField_natBits (n : Nat) :
    signField (natBits sp.width n) = decide (n / 2 ^ (sp.f + sp.e) % 2 = 1) := by
  unfold signField FSpec.width
  rw [show sp.f + sp.e + 1 = (sp.f + sp.e) + 1 by rfl, msb_natBits]

/-- The value a pattern denotes. -/
def dec (a : BV) : FVal := decode sp a.bits

/-- The three fields of a pattern: the fraction, the exponent, the sign. -/
def BV.frac (a : BV) : Nat := a.v % 2 ^ sp.f
def BV.expo (a : BV) : Nat := a.v / 2 ^ sp.f % 2 ^ sp.e
def BV.sgn (a : BV) : Bool := decide (a.v / 2 ^ (sp.f + sp.e) % 2 = 1)

theorem dec_eq (a : BV) (h : a.w = sp.width) :
    dec sp a = if a.expo sp = sp.maxExp then
        (if a.frac sp = 0 then FVal.inf (a.sgn sp) else FVal.nan)
      else FVal.fin (a.sgn sp) (scaledMag sp.f (a.expo sp) (a.frac sp)) := by
  unfold dec decode BV.bits
  rw [h, fracField_natBits, expField_natBits, signField_natBits]
  rfl

end FloatBv
