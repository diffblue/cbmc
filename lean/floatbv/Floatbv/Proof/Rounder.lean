/-
Module: Rounding the fraction and the exponent

`fractionRoundingDecision_enc`: `fraction_rounding_decision` decides to
round up exactly as `roundUp` (`Spec/Round.lean`) does, from the lowest
kept bit, the rounding bit and the sticky bit, in every rounding mode.

`roundFraction_enc`: `round_fraction` drops the low bits of the fraction and
adds the rounding decision; a carry out of the fraction increments the
exponent.

`roundExponent_enc`: `round_exponent` keeps the exponent in range, and on
overflow sets the infinity flag or the largest finite value.
-/

import Floatbv.Proof.Normalize

namespace Floatbv

open Flattening

variable (P : PropIface)

/-! ## Bits of a vector -/

theorem litAt_toNat (σ : Asg) : ∀ (fr : Bv) (i : Nat), i < fr.length →
    ((litAt fr i).eval σ).toNat = toNat σ fr / 2 ^ i % 2
  | [], i, h => by simp at h
  | x :: xs, 0, _ => by
    simp only [litAt, List.getD_cons_zero, toNat_cons, Nat.pow_zero, Nat.div_one]
    have := Bool.toNat_le_one (x.eval σ)
    omega
  | x :: xs, i + 1, h => by
    have ih := litAt_toNat σ xs i (by simpa using h)
    simp only [litAt, List.getD_cons_succ] at ih ⊢
    rw [ih, toNat_cons, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    have := Bool.toNat_le_one (x.eval σ)
    have h2 : ((x.eval σ).toNat + 2 * toNat σ xs) / 2 = toNat σ xs := by omega
    rw [h2]

theorem litAt_eval (σ : Asg) (fr : Bv) (i : Nat) (h : i < fr.length) :
    (litAt fr i).eval σ = true ↔ toNat σ fr / 2 ^ i % 2 = 1 := by
  have := litAt_toNat σ fr i h
  cases hh : (litAt fr i).eval σ <;> simp [hh] at this ⊢ <;> omega

theorem below_litAt {n : Nat} {a : Bv} (h : HasBelow.below n a) (i : Nat) :
    (litAt a i).Below n := litAt_below h i

/-- The rounding bit and the lowest kept bit, as comparisons. -/
theorem round_bits (N x : Nat) (hx : 1 ≤ x) :
    (N / 2 ^ (x - 1) % 2 = 1 ↔ 2 ^ (x - 1) ≤ N % 2 ^ x) ∧
    N % 2 ^ x % 2 ^ (x - 1) = N % 2 ^ (x - 1) := by
  have hK : 2 ^ x = 2 * 2 ^ (x - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hp : 0 < 2 ^ (x - 1) := Nat.two_pow_pos _
  refine ⟨?_, Nat.mod_mod_of_dvd _ (by rw [hK]; exact Nat.dvd_mul_left _ _)⟩
  generalize 2 ^ (x - 1) = P at *
  rw [hK, Nat.mul_comm 2 P, Nat.mod_mul]
  have hlt := Nat.mod_lt N hp
  rcases Nat.mod_two_eq_zero_or_one (N / P) with h | h <;> rw [h] <;> omega

theorem ModeBits.Below.mono {mb : ModeBits} {n m : Nat} (h : n ≤ m) (hb : mb.Below n) :
    mb.Below m :=
  ⟨hb.1.mono h, hb.2.1.mono h, hb.2.2.1.mono h, hb.2.2.2.1.mono h, hb.2.2.2.2.mono h⟩

/-- `fraction_rounding_decision`. -/
theorem fractionRoundingDecision_enc {s : P.St} {mb : ModeBits} {sign : Lit} {fr : Bv}
    (destBits : Nat) (hmb : mb.Below (P.next s)) (hsign : sign.Below (P.next s))
    (hfr : HasBelow.below (P.next s) fr) (hd : 1 ≤ destBits) (hx : destBits + 2 ≤ fr.length) :
    Encodes P s (fractionRoundingDecision P mb destBits sign fr s) (fun _ => True)
      (fun σ o => ∀ rm, mb.Denotes σ rm →
        o.eval σ = roundUp rm (sign.eval σ) (toNat σ fr / 2 ^ (fr.length - destBits))
          (toNat σ fr % 2 ^ (fr.length - destBits)) (fr.length - destBits)) := by
  unfold fractionRoundingDecision
  simp only []
  rw [ite_pos' (show 2 ≤ fr.length - destBits by omega)]
  have hl : HasBelow.below (P.next s) (extract fr 0 (fr.length - destBits - 2)) :=
    below_drop' (below_take' hfr _) _
  refine Encodes.bind (P.lorL_enc hl) fun l1 b1 => ?_
  refine Encodes.bind (P.lor_enc (Lit.Below.mono l1 (below_litAt hfr (fr.length - destBits))) b1) fun l2 b2 => ?_
  refine Encodes.bind (P.land_enc (Lit.Below.mono (by omega) (below_litAt hfr (fr.length - destBits - 1))) b2)
    fun l3 b3 => ?_
  refine Encodes.bind (P.lor_enc (Lit.Below.mono (by omega) (below_litAt hfr (fr.length - destBits - 1)))
    (Lit.Below.mono (by omega) b1)) fun l4 b4 => ?_
  refine Encodes.bind (P.land_enc (Lit.below_not.mpr (Lit.Below.mono (by omega) hsign)) b4)
    fun l5 b5 => ?_
  refine Encodes.bind (P.lor_enc (Lit.Below.mono (by omega) (below_litAt hfr (fr.length - destBits - 1)))
    (Lit.Below.mono (by omega) b1)) fun l6 b6 => ?_
  refine Encodes.bind (P.land_enc (Lit.Below.mono (by omega) hsign) b6) fun l7 b7 => ?_
  refine Encodes.bind (P.newVariable_enc _) fun l8 b8 => ?_
  refine Encodes.bind (P.lselect_enc (Lit.Below.mono (by omega) hmb.2.2.2.2)
    (Lit.Below.mono (by omega) (below_litAt hfr (fr.length - destBits - 1))) b8) fun l9 b9 => ?_
  refine Encodes.bind (P.lselect_enc (Lit.Below.mono (by omega) hmb.2.1) (show (Lit.const false).Below _ from trivial) b9)
    fun l10 b10 => ?_
  refine Encodes.bind (P.lselect_enc (Lit.Below.mono (by omega) hmb.2.2.2.1)
    (Lit.Below.mono (by omega) b7) b10) fun l11 b11 => ?_
  refine Encodes.bind (P.lselect_enc (Lit.Below.mono (by omega) hmb.2.2.1)
    (Lit.Below.mono (by omega) b5) b11) fun l12 b12 => ?_
  refine (P.lselect_enc (Lit.Below.mono (by omega) hmb.1)
    (Lit.Below.mono (by omega) b3) b12).mono ?_
  intro σ _ rF r12 r11 r10 r9 _ r7 r6 r5 r4 r3 r2 r1 rm hD
  rw [r12, r11, r10, r9] at rF
  rw [r2] at r3
  rw [r4, Lit.eval_not] at r5
  rw [r6] at r7
  rw [r3, r5, r7] at rF
  have hxlen : 2 ≤ fr.length - destBits := by omega
  have hsticky : Lit.eval σ (P.lorL (extract fr 0 (fr.length - destBits - 2)) s).1 =
      decide (toNat σ fr % 2 ^ (fr.length - destBits - 1) ≠ 0) := by
    rw [r1]
    have h1 := toNat_extract σ fr 0 (fr.length - destBits - 2)
    rw [show fr.length - destBits - 2 + 1 = fr.length - destBits - 1 by omega] at h1
    simp only [Nat.pow_zero, Nat.div_one] at h1
    have h2 := toNat_eq_zero_iff σ (extract fr 0 (fr.length - destBits - 2))
    rw [h1] at h2
    cases hh : (extract fr 0 (fr.length - destBits - 2)).any (Lit.eval σ)
    · simp [hh] at h2 ⊢; exact h2
    · simp [hh] at h2 ⊢; exact h2
  have hlsb := litAt_eval σ fr (fr.length - destBits) (by omega)
  have hrb := litAt_eval σ fr (fr.length - destBits - 1) (by omega)
  rw [rF]
  generalize Lit.eval σ (litAt fr (fr.length - destBits)) = lsb at *
  generalize Lit.eval σ (litAt fr (fr.length - destBits - 1)) = rbv at *
  generalize Lit.eval σ (P.lorL (extract fr 0 (fr.length - destBits - 2)) s).fst = stk at *
  have hbits := round_bits (toNat σ fr) (fr.length - destBits) (by omega)
  have hrt := roundUp_eq rm (sign.eval σ) (toNat σ fr / 2 ^ (fr.length - destBits))
    (toNat σ fr % 2 ^ (fr.length - destBits)) (fr.length - destBits) (by omega)
    (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [hrt]
  generalize toNat σ fr = N at *
  generalize fr.length - destBits = x at *
  have hl : lsb = (N / 2 ^ x % 2 == 1) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; exact hlsb
  have hr : rbv = decide (2 ^ (x - 1) ≤ N % 2 ^ x) := by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; rw [← hbits.1]; exact hrb
  have hs : stk = decide (N % 2 ^ x % 2 ^ (x - 1) ≠ 0) := by rw [hbits.2]; exact hsticky
  rw [hl, hr, hs]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hD
  cases rm <;> simp [rup, h1, h2, h3, h4, h5]

/-! ## `round_fraction` -/

/-- The number of low bits `round_fraction` drops. -/
def rfx (sp : FSpec) (u : UFloat) : Nat := u.fraction.length - (sp.f + 1)

/-- The kept bits, as a number. -/
def rfM0 (σ : Asg) (sp : FSpec) (u : UFloat) : Nat := toNat σ u.fraction / 2 ^ rfx sp u

/-- The kept bits after the rounding decision, before the wrap-around. -/
def rfM (rm : RM) (σ : Asg) (sp : FSpec) (u : UFloat) : Nat :=
  rfM0 σ sp u + (roundUp rm (u.sign.eval σ) (rfM0 σ sp u) (toNat σ u.fraction % 2 ^ rfx sp u)
    (rfx sp u)).toNat

theorem toNat_msb (σ : Asg) (bv : Bv) (h : bv ≠ []) :
    (signBit bv).eval σ = true ↔ 2 ^ (bv.length - 1) ≤ toNat σ bv := by
  obtain ⟨L, m, rfl⟩ := concat_of_ne_nil h
  rw [signBit_concat, toNat_concat]
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  have := toNat_lt σ L
  cases hm : m.eval σ <;> simp <;> omega

theorem emod_incr (M a a' c k t : Int) (_hM : 0 < M) (ha : a % M = a' % M)
    (h : t + M * k = a' + c) (ht0 : 0 ≤ t) (htM : t < M) : (a + c) % M = t := by
  have h1 : (a + c) % M = (a' + c) % M := by rw [Int.add_emod, ha, ← Int.add_emod]
  rw [h1, ← h, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt ht0 htM

theorem below_ufloat_fraction {n : Nat} {u : UFloat} (h : HasBelow.below n u) :
    HasBelow.below n u.fraction := h.2.2.2.2.1

/-- `round_fraction`, when the fraction has at least `f + 3` bits (it has,
after `denormalization_shift`). -/
theorem roundFraction_enc (sp : FSpec) {s : P.St} {mb : ModeBits} {u : UFloat}
    (hmb : mb.Below (P.next s)) (hu : HasBelow.below (P.next s) u)
    (hlen : sp.f + 3 ≤ u.fraction.length) (hex0 : u.exponent ≠ []) :
    Encodes P s (roundFraction P sp mb u s) (fun _ => True)
      (fun σ out => out.fraction.length = sp.f + 1 ∧ out.exponent.length = u.exponent.length ∧
        out.sign = u.sign ∧ out.NaN = u.NaN ∧ out.infinity = u.infinity ∧ out.zero = u.zero ∧
        ∀ rm, mb.Denotes σ rm →
          toNat σ out.fraction =
            (if rfM rm σ sp u = 2 ^ (sp.f + 1) then 2 ^ sp.f else rfM rm σ sp u) ∧
          (toInt σ u.exponent + 1 < 2 ^ (u.exponent.length - 1) →
            toInt σ out.exponent = toInt σ u.exponent +
              (if rfM rm σ sp u = 2 ^ (sp.f + 1) ∨
                  (rfM0 σ sp u < 2 ^ sp.f ∧ 2 ^ sp.f ≤ rfM rm σ sp u) then 1 else 0))) := by
  unfold roundFraction
  simp only []
  rw [ite_neg' (show ¬ (u.fraction.length < sp.f + 1) by omega),
    ite_neg' (show ¬ (u.fraction.length = sp.f + 1) by omega)]
  have hfr := below_ufloat_fraction hu
  have hsign : u.sign.Below (P.next s) := hu.1
  have hfr' : HasBelow.below (P.next s) (extract u.fraction (u.fraction.length - (sp.f + 1))
      (u.fraction.length - 1)) := below_drop' (below_take' hfr _) _
  refine Encodes.bind (fractionRoundingDecision_enc P (destBits := sp.f + 1) hmb hsign hfr
    (by omega) (by omega)) fun l1 b1 => ?_
  refine Encodes.bind (incrementer_enc P _ _ _ (Bv.below_mono l1 hfr') b1) fun l2 b2 => ?_
  have hold := Lit.Below.mono l2 (below_signBit (Bv.below_mono l1 hfr'))
  refine Encodes.bind (P.land_enc hold (Lit.below_not.mpr (below_signBit b2.1))) fun l3 b3 => ?_
  refine Encodes.bind (P.land_enc (Lit.below_not.mpr (Lit.Below.mono l3 hold))
    (Lit.Below.mono l3 (below_signBit b2.1))) fun l4 b4 => ?_
  refine Encodes.bind (P.lor_enc (Lit.Below.mono l4 b3) b4) fun l5 b5 => ?_
  refine Encodes.bind (incrementer_enc P _ _ _ (Bv.below_mono (by omega) hu.2.2.2.2.2) b5)
    fun l6 b6 => ?_
  refine Encodes.bind (P.lor_enc (Lit.Below.mono (by omega) (below_signBit b2.1))
    (Lit.Below.mono (by omega) b3)) fun l7 b7 => ?_
  refine Encodes.pure ⟨Lit.Below.mono (by omega) hu.1, Lit.Below.mono (by omega) hu.2.1,
      Lit.Below.mono (by omega) hu.2.2.1, Lit.Below.mono (by omega) hu.2.2.2.1, ?_,
      Bv.below_mono l7 b6.1⟩ ?_
  · refine Bv.below_append.mpr ⟨?_, fun l hl => ?_⟩
    · rw [List.dropLast_eq_take]
      exact below_take' (Bv.below_mono (by omega) b2.1) _
    · simp only [List.mem_singleton] at hl
      rw [hl]; exact b7
  intro σ r7 ⟨hl6, hv6⟩ r5 r4 r3 ⟨hl2, hv2⟩ r1
  simp only [] at *
  generalize hfrdef : extract u.fraction (u.fraction.length - (sp.f + 1)) (u.fraction.length - 1) = fr
    at *
  clear l1 l2 l3 l4 l5 l6 l7 b1 b2 b3 b4 b5 b6 b7 hold hfr'
  generalize (fractionRoundingDecision P mb (sp.f + 1) u.sign u.fraction s).1 = inc at *
  generalize (fractionRoundingDecision P mb (sp.f + 1) u.sign u.fraction s).2 = st1 at *
  generalize incrementer P fr inc st1 = fr1p at *
  generalize (P.land (signBit fr) (signBit fr1p.1.1).not fr1p.2).1 = ov at *
  generalize (P.land (signBit fr) (signBit fr1p.1.1).not fr1p.2).2 = st3 at *
  generalize (P.land (signBit fr).not (signBit fr1p.1.1) st3).1 = s2n at *
  generalize (P.land (signBit fr).not (signBit fr1p.1.1) st3).2 = st4 at *
  generalize (P.lor ov s2n st4).1 = c at *
  generalize (P.lor ov s2n st4).2 = st5 at *
  generalize incrementer P u.exponent c st5 = expp at *
  generalize (P.lor (signBit fr1p.1.1) ov expp.2).1 = top at *
  generalize (P.lor (signBit fr1p.1.1) ov expp.2).2 = st7 at *
  obtain ⟨⟨F1, cy⟩, st2⟩ := fr1p
  obtain ⟨⟨E1, cy6⟩, st6⟩ := expp
  simp only [] at *
  have hn : sp.f + 3 ≤ u.fraction.length := hlen
  have hlenfr : fr.length = sp.f + 1 := by
    rw [← hfrdef]; simp [extract]; omega
  have hF1l : F1.length = sp.f + 1 := by rw [hl2, hlenfr]
  obtain ⟨L, m, hFm⟩ : ∃ L m, F1 = L ++ [m] := concat_of_ne_nil (by
    apply List.ne_nil_of_length_pos; omega)
  have hLl : L.length = sp.f := by rw [hFm] at hF1l; simpa using hF1l
  have hfrv : toNat σ fr = toNat σ u.fraction / 2 ^ (u.fraction.length - (sp.f + 1)) := by
    rw [← hfrdef, toNat_extract, show u.fraction.length - 1 + 1 = u.fraction.length by omega,
      Nat.mod_eq_of_lt (toNat_lt σ u.fraction)]
  refine ⟨?_, hl6, trivial, trivial, trivial, trivial, ?_⟩
  · rw [hFm]; simp [hLl]
  intro rm hD
  have hinc := r1 rm hD
  have hM : rfM rm σ sp u = toNat σ fr + (Lit.eval σ inc).toNat := by
    unfold rfM rfM0 rfx; rw [hinc, hfrv]
  have hM0 : rfM0 σ sp u = toNat σ fr := by unfold rfM0 rfx; rw [hfrv]
  rw [hM, hM0]
  have hold := toNat_msb σ fr (by apply List.ne_nil_of_length_pos; omega)
  rw [hlenfr, Nat.add_sub_cancel] at hold
  have hnew := toNat_msb σ F1 (by apply List.ne_nil_of_length_pos; omega)
  rw [hF1l, Nat.add_sub_cancel, hFm, signBit_concat, ← hFm] at hnew
  rw [hFm, signBit_concat] at r3 r4 r7
  have hF1v : toNat σ F1 = toNat σ L + 2 ^ sp.f * (m.eval σ).toNat := by
    rw [hFm, toNat_concat, hLl]
  have hTv : toNat σ (List.dropLast F1 ++ [top]) = toNat σ L + 2 ^ sp.f * (top.eval σ).toNat := by
    rw [hFm, dropLast_concat', toNat_concat, hLl]
  have hm0lt := toNat_lt σ fr
  rw [hlenfr] at hm0lt
  have hLlt := toNat_lt σ L
  rw [hLl] at hLlt
  have hile := Bool.toNat_le_one (inc.eval σ)
  have hcyle := Bool.toNat_le_one (cy.eval σ)
  rw [hlenfr] at hv2
  have hP : 2 ^ (sp.f + 1) = 2 * 2 ^ sp.f := by rw [Nat.pow_succ]; omega
  have hPpos : 0 < 2 ^ sp.f := Nat.two_pow_pos _
  rw [hTv, hP]
  rw [hP] at hv2 hm0lt
  generalize 2 ^ sp.f = P at *
  generalize toNat σ fr = m0 at *
  generalize toNat σ L = a at *
  generalize toNat σ F1 = f1 at *
  refine ⟨?_, ?_⟩
  · rw [r7, r3]
    cases hm : m.eval σ <;> cases ho : (signBit fr).eval σ <;> cases hcy : cy.eval σ <;>
      simp [hm, ho, hcy] at hnew hold hF1v hv2 r7 ⊢ <;> first | omega | (split <;> omega)
  · intro hr
    have hcv : ((c.eval σ).toNat : Int) = if m0 + (inc.eval σ).toNat = 2 * P ∨
        (m0 < P ∧ P ≤ m0 + (inc.eval σ).toNat) then 1 else 0 := by
      rw [r5, r3, r4]
      cases hm : m.eval σ <;> cases ho : (signBit fr).eval σ <;> cases hcy : cy.eval σ <;>
        simp [hm, ho, hcy] at hnew hold hF1v hv2 ⊢ <;> first | omega | (split <;> omega)
    rw [← hcv]
    have hne : E1 ≠ [] := by
      apply List.ne_nil_of_length_pos; rw [hl6]
      cases hu0 : u.exponent with
      | nil => exact absurd hu0 hex0
      | cons _ _ => simp
    have hrg := toInt_range σ u.exponent hex0
    have hc1 := Bool.toNat_le_one (c.eval σ)
    apply toInt_eq_of_emod σ E1 _ hne
    · rw [hl6]; omega
    · rw [hl6]; omega
    · rw [hl6]
      have hl := toNat_lt σ E1
      rw [hl6] at hl
      have hu1 := toNat_lt σ u.exponent
      have hu1' : (toNat σ u.exponent : Int) < 2 ^ u.exponent.length := by exact_mod_cast hu1
      have hl' : (toNat σ E1 : Int) < 2 ^ u.exponent.length := by exact_mod_cast hl
      have ha : toInt σ u.exponent % 2 ^ u.exponent.length =
          (toNat σ u.exponent : Int) % 2 ^ u.exponent.length := by
        rw [toInt_emod, Int.emod_eq_of_lt (by omega) hu1']
      have h : (toNat σ E1 : Int) + 2 ^ u.exponent.length * (cy6.eval σ).toNat =
          toNat σ u.exponent + (c.eval σ).toNat := by exact_mod_cast hv6
      exact emod_incr _ _ _ _ _ _ (two_pow_int_pos _) ha h (by omega) hl'

/-! ## `round_exponent` -/

theorem FSpec.bias_succ (sp : FSpec) : (sp.bias : Int) + 1 = 2 ^ (sp.e - 1) := by
  unfold FSpec.bias
  have h : 1 ≤ 2 ^ (sp.e - 1) := Nat.two_pow_pos _
  have : ((2 ^ (sp.e - 1) : Nat) : Int) = (2 : Int) ^ (sp.e - 1) := by push_cast; rfl
  omega

theorem FSpec.maxExp_int (sp : FSpec) : (sp.maxExp : Int) = 2 * sp.bias + 1 := by
  unfold FSpec.maxExp
  have h1 := sp.bias_succ
  have h2 : (2 : Nat) ^ sp.e = 2 * 2 ^ (sp.e - 1) := by
    rw [← Nat.pow_succ']; congr 1; have := sp.he; omega
  have h3 : 1 ≤ 2 ^ sp.e := Nat.two_pow_pos _
  have : ((2 ^ sp.e - 1 : Nat) : Int) = (2 : Int) ^ sp.e - 1 := by
    have : ((2 ^ sp.e : Nat) : Int) = (2 : Int) ^ sp.e := by push_cast; rfl
    omega
  rw [this]
  have h4 : (2 : Int) ^ sp.e = 2 * 2 ^ (sp.e - 1) := by
    have := congrArg (fun n : Nat => (n : Int)) h2
    simpa using this
  omega

/-- What `round_exponent` does: on overflow it sets the infinity flag or
the largest finite value (`set_to_max`). -/
theorem roundExponent_enc (sp : FSpec) {s : P.St} {mb : ModeBits} {u : UFloat}
    (hmb : mb.Below (P.next s)) (hu : HasBelow.below (P.next s) u)
    (hLe : sp.e < u.exponent.length) :
    Encodes P s (roundExponent P sp mb u s) (fun _ => True)
      (fun σ out => out.exponent.length = sp.e ∧ out.fraction.length = u.fraction.length ∧
        out.sign = u.sign ∧ out.NaN = u.NaN ∧ out.zero = u.zero ∧
        (u.infinity.eval σ = true → out.infinity.eval σ = true) ∧
        ∀ rm, mb.Denotes σ rm →
          toNat σ out.exponent = (if decide ((sp.bias : Int) + 1 ≤ toInt σ u.exponent) &&
              decide (toNat σ u.fraction ≠ 0) && !overflowToInfCpp rm (u.sign.eval σ)
            then sp.bias else toNat σ u.exponent % 2 ^ sp.e) ∧
          toNat σ out.fraction = (if decide ((sp.bias : Int) + 1 ≤ toInt σ u.exponent) &&
              decide (toNat σ u.fraction ≠ 0) && !overflowToInfCpp rm (u.sign.eval σ)
            then 2 ^ u.fraction.length - 1 else toNat σ u.fraction) ∧
          out.infinity.eval σ = (u.infinity.eval σ || (decide ((sp.bias : Int) + 1 ≤ toInt σ u.exponent) &&
              decide (toNat σ u.fraction ≠ 0) && overflowToInfCpp rm (u.sign.eval σ)))) := by
  unfold roundExponent
  simp only []
  rw [ite_neg' (show ¬ (u.exponent.length = sp.e) by omega)]
  have hex : HasBelow.below (P.next s) u.exponent := hu.2.2.2.2.2
  have hfr : HasBelow.below (P.next s) u.fraction := hu.2.2.2.2.1
  have hbs := sp.bias_succ
  have hme := sp.maxExp_int
  have hLx : 1 ≤ u.exponent.length := by omega
  have hT : (2 : Int) ^ (sp.e - 1) < 2 ^ (u.exponent.length - 1) := by
    have : 2 ^ (sp.e - 1) < 2 ^ (u.exponent.length - 1) :=
      Nat.pow_lt_pow_right (by decide) (by have := sp.he; omega)
    exact_mod_cast this
  have hc := below_buildConstant (P.next s) ((sp.maxExp : Int) - sp.bias) u.exponent.length
  refine Encodes.bind (ltOrLe_enc P false .signed (by rw [length_buildConstant])
    (by intro h; rw [h] at hLe; simp at hLe) hex hc) fun l1 b1 => ?_
  refine Encodes.bind (isZero_enc P (Bv.below_mono l1 hfr)) fun l2 b2 => ?_
  refine Encodes.bind (P.land_enc (Lit.below_not.mpr (Lit.Below.mono l2 b1))
    (Lit.below_not.mpr b2)) fun l3 b3 => ?_
  refine Encodes.bind (P.land_enc (Lit.Below.mono (by omega) hmb.2.2.1)
    (Lit.below_not.mpr (Lit.Below.mono (by omega) hu.1))) fun l4 b4 => ?_
  refine Encodes.bind (P.land_enc (Lit.Below.mono (by omega) hmb.2.2.2.1)
    (Lit.Below.mono (by omega) hu.1)) fun l5 b5 => ?_
  refine Encodes.bind (P.lor_enc (Lit.Below.mono l5 b4) b5) fun l6 b6 => ?_
  refine Encodes.bind (P.lor_enc (Lit.Below.mono (by omega) hmb.1) b6) fun l7 b7 => ?_
  refine Encodes.bind (P.land_enc (Lit.Below.mono (by omega) b3) (Lit.below_not.mpr b7))
    fun l8 b8 => ?_
  have hlg := below_buildConstant (P.next s) ((sp.maxExp : Int) - (sp.bias + 1)) sp.e
  have hl9 : (buildConstant ((sp.maxExp : Int) - (sp.bias + 1)) sp.e).length =
      (u.exponent.take sp.e).length := by
    simp only [length_buildConstant, List.length_take]; omega
  have hl10 : (inverted (zeros u.fraction.length)).length = u.fraction.length := by
    simp [inverted, zeros]
  refine Encodes.bind (select_enc P _ _ _ _ hl9 b8
    (Bv.below_mono (by omega) hlg) (Bv.below_mono (by omega) (below_take' hex _))) fun l9 b9 => ?_
  refine Encodes.bind (select_enc P _ _ _ _ hl10
    (Lit.Below.mono l9 b8) (below_inverted (below_zeros _ _))
    (Bv.below_mono (by omega) hfr)) fun l10 b10 => ?_
  refine Encodes.bind (P.land_enc (Lit.Below.mono (by omega) b3) (Lit.Below.mono (by omega) b7))
    fun l11 b11 => ?_
  refine Encodes.bind (P.lor_enc (Lit.Below.mono (by omega) hu.2.1) b11) fun l12 b12 => ?_
  refine Encodes.pure ⟨Lit.Below.mono (by omega) hu.1, b12, Lit.Below.mono (by omega) hu.2.2.1,
    Lit.Below.mono (by omega) hu.2.2.2.1, Bv.below_mono (by omega) b10, Bv.below_mono (by omega) b9⟩ ?_
  intro σ r12 r11 ⟨hl10', hv10⟩ ⟨hl9', hv9⟩ r8 r7 r6 r5 r4 r3 r2 r1
  simp only [] at *
  clear l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 hc hlg hl9 hl10
  dsimp only [signedLessThan]
  generalize ltOrLe P false u.exponent (buildConstant ((sp.maxExp : Int) - sp.bias)
    u.exponent.length) .signed s = sltp at *
  generalize isZero P u.fraction sltp.2 = zp at *
  generalize P.land sltp.1.not zp.1.not zp.2 = tlp at *
  generalize P.land mb.plusInf u.sign.not tlp.2 = a1p at *
  generalize P.land mb.minusInf u.sign a1p.2 = a2p at *
  generalize P.lor a1p.1 a2p.1 a2p.2 = o1p at *
  generalize P.lor mb.even o1p.1 o1p.2 = otip at *
  generalize P.land tlp.1 otip.1.not otip.2 = stmp at *
  generalize select P stmp.1 (buildConstant ((sp.maxExp : Int) - (sp.bias + 1)) sp.e)
    (u.exponent.take sp.e) stmp.2 = exp at *
  generalize select P stmp.1 (inverted (zeros u.fraction.length)) u.fraction exp.2 = frp at *
  generalize P.land tlp.1 otip.1 frp.2 = i1p at *
  generalize P.lor u.infinity i1p.1 i1p.2 = infp at *
  obtain ⟨slt, sst⟩ := sltp
  obtain ⟨z, zst⟩ := zp
  obtain ⟨tl, tlst⟩ := tlp
  obtain ⟨a1, a1st⟩ := a1p
  obtain ⟨a2, a2st⟩ := a2p
  obtain ⟨o1, o1st⟩ := o1p
  obtain ⟨oti, otist⟩ := otip
  obtain ⟨stm, stmst⟩ := stmp
  obtain ⟨ex, exst⟩ := exp
  obtain ⟨fr, frst⟩ := frp
  obtain ⟨i1, i1st⟩ := i1p
  obtain ⟨inf, infst⟩ := infp
  simp only [] at *
  have hmaxE : toInt σ (buildConstant ((sp.maxExp : Int) - sp.bias) u.exponent.length) =
      (sp.bias : Int) + 1 := by
    rw [toInt_buildConstant σ _ _ hLx (by
        have : (0 : Int) < 2 ^ (u.exponent.length - 1) := two_pow_int_pos _
        omega) (by omega)]
    omega
  have hslt : slt.eval σ = decide (toInt σ u.exponent < (sp.bias : Int) + 1) := by
    rw [r1]; simp [cmpSpec, hmaxE]
  have htl : tl.eval σ = (decide ((sp.bias : Int) + 1 ≤ toInt σ u.exponent) &&
      decide (toNat σ u.fraction ≠ 0)) := by
    simp only [r3, Lit.eval_not, r2, hslt]
    rcases Int.lt_or_le (toInt σ u.exponent) ((sp.bias : Int) + 1) with h | h
    · simp [h, Int.not_le.mpr h]
    · simp [Int.not_lt.mpr h, h]
  have hex_len : ex.length = sp.e := by rw [hl9', length_buildConstant]
  have hbl : toNat σ (buildConstant ((sp.maxExp : Int) - (sp.bias + 1)) sp.e) = sp.bias := by
    have h := toNat_buildConstant_int σ ((sp.maxExp : Int) - (sp.bias + 1)) sp.e
    have hlt : sp.bias < 2 ^ sp.e := by
      have := sp.bias_succ
      have h2 : (2 : Int) ^ (sp.e - 1) < 2 ^ sp.e :=
        by exact_mod_cast Nat.pow_lt_pow_right (by decide) (by have := sp.he; omega)
      have : (sp.bias : Int) < 2 ^ sp.e := by omega
      exact_mod_cast this
    have h3 : (sp.maxExp : Int) - (sp.bias + 1) = sp.bias := by omega
    have h4 : (toNat σ (buildConstant ((sp.maxExp : Int) - (sp.bias + 1)) sp.e) : Int) =
        sp.bias := by
      rw [h]; conv => lhs; rw [h3]
      exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)
    exact_mod_cast h4
  refine ⟨hex_len, ?_, trivial, trivial, trivial, ?_, ?_⟩
  · rw [hl10']; simp [inverted, zeros]
  · intro h; rw [r12, h]; simp
  intro rm hD
  have hoti : oti.eval σ = overflowToInfCpp rm (u.sign.eval σ) := by
    rw [r7, r6, r4, r5]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hD
    cases rm <;> simp [overflowToInfCpp, h1, h3, h4] <;> cases u.sign.eval σ <;> simp
  have hstm : stm.eval σ = (decide ((sp.bias : Int) + 1 ≤ toInt σ u.exponent) &&
      decide (toNat σ u.fraction ≠ 0) && !overflowToInfCpp rm (u.sign.eval σ)) := by
    rw [r8, htl, Lit.eval_not, hoti]
  have hi1 : i1.eval σ = (decide ((sp.bias : Int) + 1 ≤ toInt σ u.exponent) &&
      decide (toNat σ u.fraction ≠ 0) && overflowToInfCpp rm (u.sign.eval σ)) := by
    rw [r11, htl, hoti]
  refine ⟨?_, ?_, ?_⟩
  · have := select_toNat hv9
    rw [this, hstm, hbl, toNat_take]
  · have := select_toNat hv10
    rw [this, hstm]
    have hz := toNat_inverted σ (zeros u.fraction.length)
    have hlz : (zeros u.fraction.length).length = u.fraction.length := by simp [zeros]
    rw [hlz, toNat_zeros] at hz
    have : toNat σ (inverted (zeros u.fraction.length)) = 2 ^ u.fraction.length - 1 := by omega
    rw [this]
  · rw [r12, hi1]

end Floatbv
