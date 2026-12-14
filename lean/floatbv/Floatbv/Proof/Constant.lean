/-
Module: `build_constant` builds the pattern of the constant

`fBuildConstant_enc`: for an `ieee_float_valuet` in the form `unpack`
leaves it (a fraction of at most `f + 1` bits with hidden bit, the exponent
in `[1 - bias, bias]`, and the exponent `1 - bias` or the fraction `0`
when the hidden bit is clear), `build_constant` returns a pattern that
decodes to NaN, to the infinity, or to `F * 2^(E - f)`.
-/

import Floatbv.Impl.Constant
import Floatbv.Proof.RoundFinal
import Floatbv.Proof.Lengths

namespace Floatbv

open Flattening

variable (P : PropIface)

theorem toNat_buildConstant_nat (σ : Asg) (n w : Nat) (h : n < 2 ^ w) :
    toNat σ (buildConstant n w) = n := by
  have h1 := toNat_buildConstant_int σ (n : Int) w
  have h2 : (n : Int) % (2 : Int) ^ w = n :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast h)
  rw [h2] at h1
  exact_mod_cast h1

theorem below_const (n : Nat) (b : Bool) : (Lit.const b).Below n := trivial

/-- `build_constant`. -/
theorem fBuildConstant_enc (sp : FSpec) {s : P.St} (sign isNaN isInf : Bool) (E : Int) (F : Nat)
    (hF : F < 2 ^ (sp.f + 1)) (hE1 : 1 - (sp.bias : Int) ≤ E) (hE2 : E ≤ sp.bias)
    (hsub : F < 2 ^ sp.f → E = 1 - (sp.bias : Int) ∨ F = 0) :
    Encodes P s (fBuildConstant P sp sign isNaN isInf E F s) (fun _ => True)
      (fun σ r => r.length = sp.width ∧
        (isNaN = true → decodeBv sp σ r = FVal.nan) ∧
        (isNaN = false → isInf = true → decodeBv sp σ r = FVal.inf sign) ∧
        (isNaN = false → isInf = false →
          decodeBv sp σ r = FVal.fin sign (F * 2 ^ (E + sp.bias - 1).toNat))) := by
  unfold fBuildConstant
  have hb : HasBelow.below (P.next s) (constU sp sign isNaN isInf E F) :=
    ⟨trivial, trivial, trivial, trivial, below_buildConstant _ _ _, below_buildConstant _ _ _⟩
  refine Encodes.bind (bias_enc P sp hb (length_buildConstant _ _) (length_buildConstant _ _))
    fun l1 b1 => ?_
  have hbl := bias_length P sp (constU sp sign isNaN isInf E F) s (length_buildConstant _ _)
    (length_buildConstant _ _)
  refine (pack_enc P sp b1 (by omega) (by omega)).mono ?_
  intro σ _ ⟨hl, hn, hi, hf⟩ ⟨_, _, hs, hnn, hii, hfr, hex⟩
  generalize (bias P sp (constU sp sign isNaN isInf E F) s).1 = bu at *
  simp only [constU] at hs hnn hii hfr hex
  have hFv : toNat σ (buildConstant (F : Int) (sp.f + 1)) = F := toNat_buildConstant_nat σ F _ hF
  rw [hFv] at hfr
  have hmsb := toNat_msb σ (buildConstant (F : Int) (sp.f + 1)) (by
    apply List.ne_nil_of_length_pos; rw [length_buildConstant]; omega)
  rw [length_buildConstant, hFv, show sp.f + 1 - 1 = sp.f by omega] at hmsb
  have hb := sp.bias_pos
  have hme := sp.maxExp_nat
  have h2e := sp.two_pow_e
  have hEx : (toNat σ (buildConstant E sp.e) : Int) = E % ((2 ^ sp.e : Nat) : Int) := by
    rw [toNat_buildConstant_int]; push_cast; rfl
  have hbm := bias_mod sp E _ hEx hE1 hE2
  refine ⟨by rw [hl]; rfl, ?_, ?_, ?_⟩
  · intro h; exact hn (by rw [hnn, h]; rfl)
  · intro h1 h2
    rw [hi (by rw [hnn, h1]; rfl) (by rw [hii, h2]; rfl), hs]; rfl
  · intro h1 h2
    have hlt : toNat σ bu.exponent < 2 ^ sp.e := by
      have := toNat_lt σ bu.exponent; rwa [hbl.1] at this
    by_cases hN : 2 ^ sp.f ≤ F
    · have hx : toNat σ bu.exponent = (E + sp.bias).toNat := by
        rw [hex]; simp only [hmsb.mpr hN, ↓reduceIte]; exact hbm
      rw [hf (by rw [hnn, h1]; rfl) (by rw [hii, h2]; rfl) (by
          rw [Nat.mod_eq_of_lt hlt, hx]; omega), hs, Nat.mod_eq_of_lt hlt, hx, hfr]
      show FVal.fin sign _ = FVal.fin sign _
      rw [scaledMag_pos _ _ _ (by omega), Nat.mod_mod]
      have : F % 2 ^ sp.f = F - 2 ^ sp.f := by
        rw [Nat.mod_eq_sub_mod hN, Nat.mod_eq_of_lt (by
          have : 2 ^ (sp.f + 1) = 2 * 2 ^ sp.f := by rw [Nat.pow_succ]; omega
          omega)]
      rw [this, show 2 ^ sp.f + (F - 2 ^ sp.f) = F by omega,
        show (E + sp.bias).toNat - 1 = (E + sp.bias - 1).toNat by omega]
    · have hx : toNat σ bu.exponent = 0 := by
        rw [hex]
        have : Lit.eval σ (signBit (buildConstant (F : Int) (sp.f + 1))) = false := by
          cases hh : Lit.eval σ (signBit (buildConstant (F : Int) (sp.f + 1)))
          · rfl
          · exact absurd (hmsb.mp hh) hN
        simp only [this, Bool.false_eq_true, ↓reduceIte]
      rw [hf (by rw [hnn, h1]; rfl) (by rw [hii, h2]; rfl) (by
          rw [Nat.mod_eq_of_lt hlt, hx]; omega), hs, Nat.mod_eq_of_lt hlt, hx, hfr]
      show FVal.fin sign _ = FVal.fin sign _
      rw [scaledMag_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      rcases hsub (by omega) with h | h
      · rw [h, show (1 - (sp.bias : Int) + sp.bias - 1).toNat = 0 by omega]; simp
      · rw [h]; simp

end Floatbv
