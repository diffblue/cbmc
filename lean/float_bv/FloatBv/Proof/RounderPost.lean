/-
Module: `round_fraction`, `round_exponent`, `bias` and `pack` together

From the denormalized fraction onwards the rounder only needs a few numbers:
the fraction `R` and its width `W`, the exponent `Ed`, and the rounding mode.
-/

import FloatBv.Proof.RounderMag

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

theorem post_spec (b : RMBits) (rm : RM) (hb : b.Denotes rm) (u : UFloat) (W R : Nat)
    (hfr : u.fraction = ⟨W, R⟩) (hW : sp.f + 3 ≤ W) (hR : R < 2 ^ W)
    (hew : sp.e + 1 ≤ u.exponent.w) (hewf : u.exponent.Wf) (Ed : Int)
    (hEd : u.exponent.toInt = Ed) (m0 MN F2 : Nat) (Ed' : Int)
    (hm0 : m0 = R / 2 ^ (W - (sp.f + 1)))
    (hMN : MN = m0 + incN rm u.sign R (W - (sp.f + 1)))
    (hF2 : F2 = if MN = 2 ^ (sp.f + 1) then 2 ^ sp.f else MN)
    (hEd' : Ed' = Ed + if MN = 2 ^ (sp.f + 1) ∨ (m0 < 2 ^ sp.f ∧ MN = 2 ^ sp.f) then 1 else 0)
    (hrange : (MN = 2 ^ (sp.f + 1) ∨ (m0 < 2 ^ sp.f ∧ MN = 2 ^ sp.f)) →
      Ed + 1 < 2 ^ (u.exponent.w - 1))
    (hInv : F2 = 0 ∨ (2 ^ sp.f ≤ F2 ∧ 1 - (sp.bias : Int) ≤ Ed') ∨
      (F2 < 2 ^ sp.f ∧ Ed' = -(sp.bias : Int)))
    (hF2lt : F2 < 2 ^ (sp.f + 1)) :
    (pack (bias sp (roundExponent sp b (roundFraction sp b u)))).w = sp.width ∧
    dec sp (pack (bias sp (roundExponent sp b (roundFraction sp b u)))) =
      if u.NaN then FVal.nan else if u.infinity then FVal.inf u.sign
      else if (sp.maxExp : Int) - sp.bias ≤ Ed' ∧ F2 ≠ 0 then
        (if otiC rm u.sign then FVal.inf u.sign else FVal.fin u.sign sp.maxN)
      else FVal.fin u.sign (if 2 ^ sp.f ≤ F2 then F2 * 2 ^ ((Ed' + sp.bias - 1).toNat) else F2) := by
  have hex2 : 2 ≤ u.exponent.w := by have := sp.he; omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := roundFraction_spec sp b rm hb u W R hfr hW hR hex2 hewf Ed
    hEd m0 MN hm0 hMN hrange
  rw [← hF2] at h4
  rw [← hEd'] at h7
  have := finish_spec sp b rm hb (roundFraction sp b u) F2 h4 hF2lt (by rw [h5]; exact hew) h6 Ed'
    h7 hInv
  rw [h1, h2, h3] at this
  exact this

end FloatBv
