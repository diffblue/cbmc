/-
Module: `add_sub`, putting the stages together

`addSub_final` is the arithmetic of the whole of `add_sub`, on the values
the stages of `addSubCore` leave: from the posts of the alignment, shift,
sum, exponent, flag and `round_and_pack` stages to the statement that the
result is `roundValCpp` of the exact sum.  It does not mention circuits,
so `addSubCore_enc` can apply it to whatever the stages produced.
-/

import Floatbv.Proof.AddSubCore

namespace Floatbv

open Flattening

theorem roundValCpp_zero (sp : FSpec) (rm : RM) (s : Bool) (X : Int) :
    roundValCpp sp rm (XVal.fin s 0 X) = FVal.fin s 0 := by
  rw [roundValCpp_fin]
  have : roundMag sp rm s 0 X = 0 := by unfold roundMag; simp
  rw [this]
  simp

theorem addSub_final (sp : FSpec) (σ : Asg) (mb : ModeBits) (u1 u2 : UFloat)
    (al : Lit × Bv × Bv × Bv × Bv) (sh : Bv × Bv) (sl : Lit) (sm fr ex : Bv) (res : UFloat)
    (out : Bv)
    (hf1 : u1.fraction.length = sp.f + 1) (hf2 : u2.fraction.length = sp.f + 1)
    (hwide : sp.f + 6 + 2 ^ sp.e ≤ 2 ^ (max (addressBits sp.f) sp.e + 1) + 1)
    (hal2 : al.1.eval σ = decide (toInt σ u1.exponent < toInt σ u2.exponent) ∧
        al.2.1.length = sp.e ∧ toInt σ al.2.1 = max (toInt σ u1.exponent) (toInt σ u2.exponent) ∧
        al.2.2.1.length = sp.f + 1 ∧ toNat σ al.2.2.1 =
          (if toInt σ u1.exponent < toInt σ u2.exponent then toNat σ u2.fraction
            else toNat σ u1.fraction) ∧
        al.2.2.2.1.length = sp.f + 1 ∧ toNat σ al.2.2.2.1 =
          (if toInt σ u1.exponent < toInt σ u2.exponent then toNat σ u1.fraction
            else toNat σ u2.fraction) ∧
        al.2.2.2.2.length = addressBits (sp.f + 3) ∧
        toNat σ al.2.2.2.2 = (if (toInt σ u1.exponent - toInt σ u2.exponent).natAbs <
            2 ^ addressBits (sp.f + 3) then (toInt σ u1.exponent - toInt σ u2.exponent).natAbs
          else 2 ^ addressBits (sp.f + 3) - 1))
    (hsh2 : sh.1.length = sp.f + 6 ∧ toNat σ sh.1 = 8 * toNat σ al.2.2.1 ∧
        sh.2.length = sp.f + 6 ∧
        toNat σ sh.2 = addSubShift (8 * toNat σ al.2.2.2.1) (toNat σ al.2.2.2.2))
    (hlx : sl.eval σ = xor (u1.sign.eval σ) (u2.sign.eval σ))
    (hsum : sm.length = sp.f + 6 ∧
        (toNat σ sh.1 < 2 ^ (sp.f + 6 - 2) → toNat σ sh.2 < 2 ^ (sp.f + 6 - 2) →
          toInt σ sm = (toNat σ sh.1 : Int) +
            (if sl.eval σ then -(toNat σ sh.2 : Int) else toNat σ sh.2)))
    (habs : fr.length = sm.length ∧ toNat σ fr = (toInt σ sm).natAbs)
    (hex : ex.length = sp.e + 1 ∧ toInt σ ex = toInt σ al.2.1 + 2)
    (hfl : res.NaN.eval σ = addSubNaN (u1.infinity.eval σ) (u2.infinity.eval σ) (u1.NaN.eval σ)
          (u2.NaN.eval σ) (u1.sign.eval σ) (u2.sign.eval σ) ∧
        res.infinity.eval σ = (!res.NaN.eval σ && (u1.infinity.eval σ || u2.infinity.eval σ)) ∧
        (res.infinity.eval σ = true →
          res.sign.eval σ = if u1.infinity.eval σ then u1.sign.eval σ else u2.sign.eval σ) ∧
        (res.NaN.eval σ = false → res.infinity.eval σ = false →
          res.sign.eval σ = if fr.any (Lit.eval σ) = false then
              (if mb.minusInf.eval σ then (u1.sign.eval σ || u2.sign.eval σ)
                else (u1.sign.eval σ && u2.sign.eval σ))
            else xor (if al.1.eval σ then u2.sign.eval σ else u1.sign.eval σ)
              ((signBit sm).eval σ)) ∧
        res.fraction = fr ∧ res.exponent = ex)
    (hR : out.length = sp.width ∧
        (res.NaN.eval σ = true → decodeBv sp σ out = FVal.nan) ∧
        (res.NaN.eval σ = false → res.infinity.eval σ = true →
          decodeBv sp σ out = FVal.inf (res.sign.eval σ)) ∧
        ∀ rm, mb.Denotes σ rm → res.NaN.eval σ = false → res.infinity.eval σ = false →
          ExpWide sp res σ → decodeBv sp σ out = roundValCpp sp rm (ufVal σ res)) :
    out.length = sp.width ∧
      ∀ rm, mb.Denotes σ rm → AddSubFinOK sp σ u1 → AddSubFinOK sp σ u2 →
        AddSubDistOK sp σ u1 u2 → decodeBv sp σ out = roundValCpp sp rm (uAddX sp rm σ u1 u2) := by
  obtain ⟨hlen, hnanR, hinfR, hfinR⟩ := hR
  obtain ⟨fNaN, fInf, fInfS, fFinS, hrf, hre⟩ := hfl
  refine ⟨hlen, fun rm hD hok1 hok2 hdist => ?_⟩
  unfold uAddX
  simp only [addSubNaN] at fNaN
  by_cases hn : (u1.NaN.eval σ || u2.NaN.eval σ) = true
  · rw [ite_pos' hn]
    have : res.NaN.eval σ = true := by rw [fNaN]; simp at hn; simp [hn]
    rw [hnanR this]; rfl
  · have hn1 : u1.NaN.eval σ = false := by simp at hn; exact hn.1
    have hn2 : u2.NaN.eval σ = false := by simp at hn; exact hn.2
    rw [ite_neg' hn]
    by_cases hi1 : u1.infinity.eval σ = true
    · rw [ite_pos' hi1]
      by_cases hc : (u2.infinity.eval σ && (u1.sign.eval σ != u2.sign.eval σ)) = true
      · rw [ite_pos' hc]
        have : res.NaN.eval σ = true := by
          rw [fNaN]; simp at hc; simp [hi1, hc.1, hc.2]
        rw [hnanR this]; rfl
      · rw [ite_neg' hc]
        have h0 : res.NaN.eval σ = false := by
          rw [fNaN]
          simp at hc
          by_cases h2 : u2.infinity.eval σ = true
          · have := hc h2; simp [hn1, hn2, hi1, h2, this]
          · have h2' : u2.infinity.eval σ = false := by simpa using h2
            simp [hn1, hn2, h2']
        have h1 : res.infinity.eval σ = true := by rw [fInf, h0]; simp [hi1]
        rw [hinfR h0 h1, fInfS h1, ite_pos' hi1]; rfl
    · have hi1' : u1.infinity.eval σ = false := by simpa using hi1
      rw [ite_neg' hi1]
      by_cases hi2 : u2.infinity.eval σ = true
      · rw [ite_pos' hi2]
        have h0 : res.NaN.eval σ = false := by rw [fNaN]; simp [hn1, hn2, hi1']
        have h1 : res.infinity.eval σ = true := by rw [fInf, h0]; simp [hi2]
        rw [hinfR h0 h1, fInfS h1, ite_neg' hi1]; rfl
      · have hi2' : u2.infinity.eval σ = false := by simpa using hi2
        rw [ite_neg' hi2]
        have h0 : res.NaN.eval σ = false := by rw [fNaN]; simp [hn1, hn2, hi1', hi2']
        have h1 : res.infinity.eval σ = false := by rw [fInf, h0]; simp [hi1', hi2']
        obtain ⟨hc, hbel, hbev, hn1l, hn1v, hn2l, hn2v, hll, hlv⟩ := hal2
        obtain ⟨hs1l, hs1v, hs2l, hs2v⟩ := hsh2
        obtain ⟨hE1, hh1⟩ := hok1 hn1 hi1'
        obtain ⟨hE2, hh2⟩ := hok2 hn2 hi2'
        have hdist' := hdist hn1 hi1' hn2 hi2'
        have hF1 : toNat σ u1.fraction < 2 ^ (sp.f + 1) := by
          have := toNat_lt σ u1.fraction; rwa [hf1] at this
        have hF2 : toNat σ u2.fraction < 2 ^ (sp.f + 1) := by
          have := toNat_lt σ u2.fraction; rwa [hf2] at this
        obtain ⟨hv0, hv1⟩ := addSub_value sp rm (u1.sign.eval σ) (u2.sign.eval σ)
          (toNat σ u1.fraction) (toNat σ u2.fraction) (toInt σ u1.exponent) (toInt σ u2.exponent)
          (addressBits (sp.f + 3)) hF1 hF2 hE1 hE2 hh1 hh2 hdist'
        -- the signed sum
        have hnf1 : toNat σ al.2.2.1 < 2 ^ (sp.f + 1) := by
          have := toNat_lt σ al.2.2.1; rwa [hn1l] at this
        have hnf2 : toNat σ al.2.2.2.1 < 2 ^ (sp.f + 1) := by
          have := toNat_lt σ al.2.2.2.1; rwa [hn2l] at this
        have hp4 : 2 ^ (sp.f + 6 - 2) = 8 * 2 ^ (sp.f + 1) := by
          rw [show sp.f + 6 - 2 = (sp.f + 1) + 3 by omega, Nat.pow_add]; omega
        have hb1 : toNat σ sh.1 < 2 ^ (sp.f + 6 - 2) := by rw [hs1v, hp4]; omega
        have hb2 : toNat σ sh.2 < 2 ^ (sp.f + 6 - 2) := by
          have := addSubShift_le (8 * toNat σ al.2.2.2.1) (toNat σ al.2.2.2.2)
          rw [hs2v, hp4]; omega
        have hV := hsum.2 hb1 hb2
        rw [hs1v, hs2v, hlx] at hV
        have hsmne : sm ≠ [] := by
          intro h; have := hsum.1; rw [h] at this; simp at this
        have hsg := eval_signBit_iff σ sm hsmne
        -- the exponent and fraction of the result
        have hfrl : fr.length = sp.f + 6 := by rw [habs.1, hsum.1]
        have hex0 : res.exponent ≠ [] := by
          rw [hre]; intro h; have := hex.1; rw [h] at this; simp at this
        have hExpW : ExpWide sp res σ := by
          apply expWide_of_length sp res σ hex0
          have hrw : roundExpWidth sp res = max (addressBits sp.f) sp.e + 1 := by
            unfold roundExpWidth; rw [hre, hex.1]; omega
          rw [hrw, hrf, hre, hfrl, hex.1]
          simpa using hwide
        rw [hfinR rm hD h0 h1 hExpW, ufVal_fin σ res h0 h1, hrf, hre, habs.2, hfrl, hex.2, hbev]
        rw [hn1v, hn2v, hlv] at hV
        have hVeq : toInt σ sm = addSubVA (xor (u1.sign.eval σ) (u2.sign.eval σ))
            (if toInt σ u1.exponent < toInt σ u2.exponent then toNat σ u2.fraction
              else toNat σ u1.fraction)
            (addSubShift (8 * if toInt σ u1.exponent < toInt σ u2.exponent then toNat σ u1.fraction
              else toNat σ u2.fraction)
              (if (toInt σ u1.exponent - toInt σ u2.exponent).natAbs < 2 ^ addressBits (sp.f + 3) then
                (toInt σ u1.exponent - toInt σ u2.exponent).natAbs
              else 2 ^ addressBits (sp.f + 3) - 1)) := by
          rw [hV]; unfold addSubVA; push_cast; rfl
        have hX : max (toInt σ u1.exponent) (toInt σ u2.exponent) + 2 - (((sp.f + 6 : Nat) : Int) - 1)
            = max (toInt σ u1.exponent) (toInt σ u2.exponent) - sp.f - 3 := by
          push_cast; omega
        rw [hX]
        rw [hVeq] at hsg ⊢
        generalize addSubVA (xor (u1.sign.eval σ) (u2.sign.eval σ))
            (if toInt σ u1.exponent < toInt σ u2.exponent then toNat σ u2.fraction
              else toNat σ u1.fraction)
            (addSubShift (8 * if toInt σ u1.exponent < toInt σ u2.exponent then toNat σ u1.fraction
              else toNat σ u2.fraction)
              (if (toInt σ u1.exponent - toInt σ u2.exponent).natAbs < 2 ^ addressBits (sp.f + 3) then
                (toInt σ u1.exponent - toInt σ u2.exponent).natAbs
              else 2 ^ addressBits (sp.f + 3) - 1)) = VA at hv0 hv1 hsg hVeq ⊢
        have hfrv : toNat σ fr = VA.natAbs := by rw [habs.2, hVeq]
        by_cases hVz : VA = 0
        · have hany : fr.any (Lit.eval σ) = false := by
            rw [← toNat_eq_zero_iff, hfrv, hVz]; rfl
          rw [fFinS h0 h1, ite_pos' hany, hv0 hVz, hVz]
          have hz : (if mb.minusInf.eval σ then (u1.sign.eval σ || u2.sign.eval σ)
              else (u1.sign.eval σ && u2.sign.eval σ)) =
              addZeroSign rm (u1.sign.eval σ) (u2.sign.eval σ) := by
            have hm := hD.2.2.2.1
            unfold addZeroSign
            rw [hm]
            cases rm <;> cases u1.sign.eval σ <;> cases u2.sign.eval σ <;> simp
          rw [hz]
          simp only [Int.natAbs_zero]
          rw [roundValCpp_zero, roundValCpp_zero]
        · have hany : ¬ fr.any (Lit.eval σ) = false := by
            intro h
            have := (toNat_eq_zero_iff σ fr).mpr h
            rw [hfrv] at this; omega
          rw [fFinS h0 h1, ite_neg' hany, hc, hsg]
          simp only [decide_eq_true_eq]
          exact hv1 hVz
end Floatbv
