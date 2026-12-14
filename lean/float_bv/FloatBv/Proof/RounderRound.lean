/-
Module: `fraction_rounding_decision` and `round_fraction` of `float_bvt`

With `extra` bits below the kept `f + 1`, the decision is
`roundUp rm sign (v / 2^extra) (v % 2^extra) extra` of `Spec/Round.lean`,
and `round_fraction` adds it to the kept bits, carrying into the exponent
when the sum reaches `2^(f+1)` (normal overflow) or when a subnormal
becomes normal.
-/

import FloatBv.Proof.RounderDenorm

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

/-- The mode bits denote the mode `rm` (the content of `rmBits_get`). -/
def RMBits.Denotes (b : RMBits) (rm : RM) : Prop :=
  b.even = decide (rm = .even) ∧ b.zero = decide (rm = .zero) ∧
  b.plusInf = decide (rm = .plusInf) ∧ b.minusInf = decide (rm = .minusInf) ∧
  b.away = decide (rm = .away)

theorem frd_spec (b : RMBits) (rm : RM) (hb : b.Denotes rm) (s : Bool) (fr : BV)
    (hfw : sp.f + 3 ≤ fr.w) :
    fractionRoundingDecision b (sp.f + 1) s fr =
      roundUp rm s (fr.v / 2 ^ (fr.w - (sp.f + 1))) (fr.v % 2 ^ (fr.w - (sp.f + 1)))
        (fr.w - (sp.f + 1)) := by
  obtain ⟨he, hz, hp, hm, ha⟩ := hb
  obtain ⟨k, hk⟩ : ∃ k, fr.w - (sp.f + 1) = k + 2 := ⟨fr.w - (sp.f + 1) - 2, by omega⟩
  have hP := Nat.two_pow_pos (k + 1)
  have hmod : fr.v % 2 ^ (k + 2) = fr.v % 2 ^ (k + 1) + 2 ^ (k + 1) * (fr.v / 2 ^ (k + 1) % 2) :=
    Nat.mod_pow_succ
  have hlt : fr.v % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt _ hP
  have hlsb : fr.v / 2 ^ (k + 2) % 2 = fr.v / 2 ^ (k + 1) / 2 % 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  unfold fractionRoundingDecision
  simp only [hk, Nat.add_sub_cancel, Nat.le_add_left, ite_true, BV.extractbits, BV.extractbit, Nat.pow_zero,
    Nat.div_one, show k + 2 - 1 = k + 1 by omega,
    beq_one_eq_decide, he, hz, hp, hm, ha]
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one (fr.v / 2 ^ (k + 1)) with hc | hc <;>
  rcases Nat.mod_two_eq_zero_or_one (fr.v / 2 ^ (k + 2)) with hl | hl <;>
  cases rm <;>
  simp [roundUp, hc, hl] <;>
  (by_cases ht : fr.v % 2 ^ (k + 1) = 0 <;> (try simp [ht]) <;> (try omega))

theorem msb_iff (v f : Nat) (h : v < 2 ^ (f + 1)) : v / 2 ^ f % 2 = 1 ↔ 2 ^ f ≤ v := by
  have hp := Nat.two_pow_pos f
  have h1 : v / 2 ^ f < 2 := by
    rw [Nat.div_lt_iff_lt_mul hp]
    rw [Nat.pow_succ'] at h
    omega
  rw [Nat.mod_eq_of_lt h1]
  constructor
  · intro h2
    have := Nat.div_mul_le_self v (2 ^ f)
    rw [h2] at this
    omega
  · intro h2
    have : 1 ≤ v / 2 ^ f := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    omega

theorem ofInt_toInt_small (w : Nat) (hw : 2 ≤ w) (n : Int) (h0 : 0 ≤ n) (h1 : n ≤ 1) :
    (BV.ofInt w n).toInt = n ∧ (BV.ofInt w n).w = w := by
  obtain ⟨k, hk⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  subst hk
  refine ⟨?_, rfl⟩
  have hk1 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hI : (((2 ^ k : Nat)) : Int) = 2 ^ k := by push_cast; rfl
  apply toInt_ofInt
  · omega
  · omega

/-- The increment of `round_fraction` as a number. -/
def incN (rm : RM) (s : Bool) (R extra : Nat) : Nat :=
  (roundUp rm s (R / 2 ^ extra) (R % 2 ^ extra) extra).toNat

theorem incN_le (rm : RM) (s : Bool) (R extra : Nat) : incN rm s R extra ≤ 1 := by
  unfold incN; cases roundUp rm s (R / 2 ^ extra) (R % 2 ^ extra) extra <;> simp

theorem roundFraction_spec (b : RMBits) (rm : RM) (hb : b.Denotes rm) (u : UFloat) (W R : Nat)
    (hfr : u.fraction = ⟨W, R⟩) (hW : sp.f + 3 ≤ W) (hR : R < 2 ^ W) (hexw : 2 ≤ u.exponent.w)
    (hexwf : u.exponent.Wf) (Ed : Int) (hEd : u.exponent.toInt = Ed)
    (m0 MN : Nat)
    (hm0 : m0 = R / 2 ^ (W - (sp.f + 1)))
    (hMN : MN = m0 + incN rm u.sign R (W - (sp.f + 1)))
    (hrange : (MN = 2 ^ (sp.f + 1) ∨ (m0 < 2 ^ sp.f ∧ MN = 2 ^ sp.f)) →
      Ed + 1 < 2 ^ (u.exponent.w - 1)) :
    (roundFraction sp b u).sign = u.sign ∧ (roundFraction sp b u).infinity = u.infinity ∧
    (roundFraction sp b u).NaN = u.NaN ∧
    (roundFraction sp b u).fraction = ⟨sp.f + 1, if MN = 2 ^ (sp.f + 1) then 2 ^ sp.f else MN⟩ ∧
    (roundFraction sp b u).exponent.w = u.exponent.w ∧ (roundFraction sp b u).exponent.Wf ∧
    (roundFraction sp b u).exponent.toInt =
      Ed + (if MN = 2 ^ (sp.f + 1) ∨ (m0 < 2 ^ sp.f ∧ MN = 2 ^ sp.f) then 1 else 0) := by
  have hm0' : m0 < 2 ^ (sp.f + 1) := by
    rw [hm0, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    refine Nat.lt_of_lt_of_le hR (Nat.pow_le_pow_right (by decide) ?_)
    omega
  have hinc := incN_le rm u.sign R (W - (sp.f + 1))
  have hdec : fractionRoundingDecision b (sp.f + 1) u.sign ⟨W, R⟩ =
      roundUp rm u.sign m0 (R % 2 ^ (W - (sp.f + 1))) (W - (sp.f + 1)) := by
    rw [hm0]; exact frd_spec sp b rm hb u.sign ⟨W, R⟩ hW
  have hfs1 : ¬ W < sp.f + 1 := by omega
  have hfs2 : ¬ W = sp.f + 1 := by omega
  obtain ⟨sg, inf, z, nan, fr, ex⟩ := u
  simp only [] at hfr hexw hexwf hEd hrange hMN hdec ⊢
  subst hfr
  unfold roundFraction
  simp only [hfs1, hfs2, ite_false, hdec]
  have hfsw : (BV.mk W R).extractbits (W - (sp.f + 1)) (sp.f + 1) = ⟨sp.f + 1, m0⟩ := by
    unfold BV.extractbits
    simp only [BV.mk.injEq, true_and]
    rw [hm0]
    exact Nat.mod_eq_of_lt (hm0 ▸ hm0')
  have hP := Nat.two_pow_pos sp.f
  have hp1 : 2 ^ (sp.f + 1) = 2 * 2 ^ sp.f := by rw [Nat.pow_succ']
  have hres := ofBool_resize (roundUp rm sg m0 (R % 2 ^ (W - (sp.f + 1))) (W - (sp.f + 1)))
    (sp.f + 1) (by omega)
  simp only [hfsw, hres]
  have hMN' : MN = m0 + (roundUp rm sg m0 (R % 2 ^ (W - (sp.f + 1))) (W - (sp.f + 1))).toNat := by
    rw [hMN]; unfold incN; rw [← hm0]
  generalize roundUp rm sg m0 (R % 2 ^ (W - (sp.f + 1))) (W - (sp.f + 1)) = inc at *
  have hincle : inc.toNat ≤ 1 := by cases inc <;> simp
  have hMNle : MN ≤ 2 ^ (sp.f + 1) := by omega
  -- exponent
  obtain ⟨k, hk⟩ : ∃ k, ex.w = k + 1 := ⟨ex.w - 1, by omega⟩
  have hrg := toInt_range k ex hk hexwf
  have hexp : ∀ c : Bool, (c = true → Ed + 1 < 2 ^ (ex.w - 1)) →
      (ex.add (if c = true then BV.ofInt ex.w 1 else BV.ofInt ex.w 0)).toInt =
      Ed + (if c = true then 1 else 0) := by
    intro c hc
    cases c
    · simp only [Bool.false_eq_true, ite_false]
      have := ofInt_toInt_small ex.w hexw 0 (by omega) (by omega)
      exact (toInt_add k ex (BV.ofInt ex.w 0) hk _ (by rw [this.1, hEd]) this.2
        (by rw [hEd] at hrg; omega) (by rw [hEd] at hrg; omega)).1
    · simp only [ite_true]
      have hc' := hc rfl
      have := ofInt_toInt_small ex.w hexw 1 (by omega) (by omega)
      exact (toInt_add k ex (BV.ofInt ex.w 1) hk _ (by rw [this.1, hEd]) this.2
        (by rw [hEd] at hrg; omega) (by rw [hk] at hc'; simp at hc'; omega)).1
  have hexpw : ∀ c : Bool, (ex.add (if c = true then BV.ofInt ex.w 1 else BV.ofInt ex.w 0)).w = ex.w := by
    intro c; split <;> rfl
  have hexpwf : ∀ c : Bool, (ex.add (if c = true then BV.ofInt ex.w 1 else BV.ofInt ex.w 0)).Wf := by
    intro c; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hadd : (BV.mk (sp.f + 1) m0).add (BV.mk (sp.f + 1) inc.toNat) =
      ⟨sp.f + 1, MN % 2 ^ (sp.f + 1)⟩ := by
    unfold BV.add; rw [hMN']
  have hsub : sp.f + 1 - 1 = sp.f := rfl
  simp only [hadd, hsub, BV.extractbit, beq_one_eq_decide]
  by_cases hlt : MN < 2 ^ (sp.f + 1)
  · have hmod : MN % 2 ^ (sp.f + 1) = MN := Nat.mod_eq_of_lt hlt
    have hne : ¬ MN = 2 ^ (sp.f + 1) := by omega
    have e1 : decide (m0 / 2 ^ sp.f % 2 = 1) = decide (2 ^ sp.f ≤ m0) :=
      decide_eq_decide.mpr (msb_iff m0 sp.f hm0')
    have e2 : decide (MN / 2 ^ sp.f % 2 = 1) = decide (2 ^ sp.f ≤ MN) :=
      decide_eq_decide.mpr (msb_iff MN sp.f hlt)
    rw [hmod, e2, e1]
    simp only [hne, ite_false]
    refine ⟨trivial, trivial, trivial, ?_, hexpw _, hexpwf _, ?_⟩
    · by_cases ho : 2 ^ sp.f ≤ m0 <;> by_cases hn : 2 ^ sp.f ≤ MN <;>
        simp [ho, hn, BV.bor, BV.ofNat] <;> omega
    · refine (hexp _ ?_).trans ?_
      · intro hc
        apply hrange
        by_cases ho : 2 ^ sp.f ≤ m0 <;> by_cases hn : 2 ^ sp.f ≤ MN <;> simp [ho, hn] at hc ⊢ <;> omega
      · by_cases ho : 2 ^ sp.f ≤ m0 <;> by_cases hn : 2 ^ sp.f ≤ MN <;> simp [ho, hn] <;> omega
  · have hEq : MN = 2 ^ (sp.f + 1) := by omega
    have hmod : MN % 2 ^ (sp.f + 1) = 0 := by rw [hEq]; exact Nat.mod_self _
    have hm0e : m0 = 2 ^ (sp.f + 1) - 1 := by omega
    have e1 : decide (m0 / 2 ^ sp.f % 2 = 1) = true := by
      rw [decide_eq_true_iff, msb_iff m0 sp.f hm0']; omega
    rw [hmod, e1]
    simp only [Nat.zero_div, Nat.zero_mod, ite_true, Bool.true_and, hEq]
    refine ⟨trivial, trivial, trivial, ?_, hexpw _, hexpwf _, ?_⟩
    · simp [BV.bor, BV.ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    · have hc : (!decide (0 = 1) || !true && decide (0 = 1)) = true := by decide
      have h1 := hexp true (fun _ => hrange (Or.inl hEq))
      simp only [ite_true] at h1
      simp only [hc, ite_true]
      rw [h1]
      simp

end FloatBv
