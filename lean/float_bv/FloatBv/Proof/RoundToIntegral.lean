/-
Module: `round_to_integral` of `float_bvt` is IEEE roundToIntegral

For every format, rounding-mode operand holding one of the five modes (at
least three bits wide) and operand `src` of `spec.width()` bits,
`round_to_integral(src, rm)` denotes `rtiSpec sp rm (dec sp src)`: NaN and
the infinities are unchanged; a finite value is rounded to an integer in the
mode (`rtiMag`), with the sign of the operand (so `-0.3` rounds to `-0`);
a round up past the largest finite value is an infinity.
-/

import FloatBv.Proof.RtiSpec
import FloatBv.Proof.RtiArith
import FloatBv.Proof.Bits
import FloatBv.Proof.RtiGe1

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

theorem nonspecial (src : BV) (hx : src.w = sp.width)
    (h : (isnan sp src || isinf sp src || isZero src) = false) :
    src.expo sp ≠ sp.maxExp ∧ src.v % 2 ^ (sp.f + sp.e) ≠ 0 ∧
    dec sp src = FVal.fin (src.sgn sp) (scaledMag sp.f (src.expo sp) (src.frac sp)) := by
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [isnan_eq] at h1
  rw [isinf_eq] at h2
  rw [isZero_eq sp src hx] at h3
  have hE : src.expo sp ≠ sp.maxExp := by
    intro he
    by_cases hF : src.frac sp = 0
    · simp [he, hF] at h2
    · simp [he, hF] at h1
  refine ⟨hE, by simpa using h3, ?_⟩
  rw [dec_eq sp src hx]
  simp [hE]

theorem hsrc (src : BV) (hx : src.w = sp.width) (wx : src.Wf) :
    src.extractbits 0 sp.width = src := by
  unfold BV.extractbits
  cases src
  simp only [] at hx wx ⊢
  subst hx
  unfold BV.Wf at wx
  simp only [Nat.pow_zero, Nat.div_one, BV.mk.injEq, true_and]
  exact Nat.mod_eq_of_lt wx

theorem ofNat_eq_mk (w n : Nat) (h : n < 2 ^ w) : BV.ofNat w n = ⟨w, n⟩ := by
  unfold BV.ofNat; simp only [BV.mk.injEq, true_and]; exact Nat.mod_eq_of_lt h

theorem hmag (src : BV) (hx : src.w = sp.width) :
    src.band (BV.ofNat sp.width (2 ^ (sp.width - 1) - 1)) = ⟨sp.width, src.v % 2 ^ (sp.f + sp.e)⟩ := by
  have := band_mask sp src hx
  unfold magMask at this
  rw [hx] at this
  exact this

/-- `round_up` against `roundUp`, for the operands that `round_to_integral`
builds when `|x| < 1`: the integer part is zero, the dropped bits are `N`
out of `2^d`; `rbit` is "at least half" and `sticky` "not exactly half". -/
theorem roundUpB_lt1 (r : RM) (rm : BV) (w : Nat) (hw : 3 ≤ w) (hrm : rm = ⟨w, rmCode r⟩)
    (s : Bool) (N d : Nat) (_hd : 1 ≤ d) (hN : 0 < N) :
    roundUpB (RMBits.get rm) s false (decide (2 ^ (d - 1) ≤ N)) (decide (N ≠ 2 ^ (d - 1))) =
      roundUp r s 0 N d := by
  subst hrm
  obtain ⟨h1, h2, h3, h4, h5⟩ := rmBits_get r w hw
  have hp := Nat.two_pow_pos (d - 1)
  unfold roundUpB
  rw [h1, h3, h4, h5]
  cases r <;> simp [roundUp]
  all_goals (cases s <;> (apply Bool.eq_iff_iff.mpr; simp; try omega))

theorem vdiv (src : BV) (hx : src.w = sp.width) (wx : src.Wf) :
    src.v / 2 ^ (sp.f + sp.e) = (src.sgn sp).toNat := by
  have h := value_split sp src hx wx
  have hK : src.v % 2 ^ (sp.f + sp.e) < 2 ^ (sp.f + sp.e) := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [h, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hK, Nat.zero_add]

theorem onePacked_lt : onePacked sp < 2 ^ (sp.f + sp.e) := by
  obtain ⟨h1, h2, -⟩ := one_key sp
  have hp := Nat.two_pow_pos sp.f
  have hq : sp.maxExp < 2 ^ sp.e := by unfold FSpec.maxExp; have := Nat.two_pow_pos sp.e; omega
  have : 2 ^ sp.f * (sp.bias + 1) ≤ 2 ^ sp.f * 2 ^ sp.e := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.pow_add, h1, Nat.mul_succ] at *
  omega

theorem halfPacked_lt : halfPacked sp < 2 ^ (sp.f + sp.e) := by
  obtain ⟨Eh, Fh, hF, hE, hk, -⟩ := half_key sp
  have hq : sp.maxExp < 2 ^ sp.e := by unfold FSpec.maxExp; have := Nat.two_pow_pos sp.e; omega
  have : 2 ^ sp.f * (Eh + 1) ≤ 2 ^ sp.f * 2 ^ sp.e := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.pow_add, hk]
  rw [Nat.mul_succ] at this
  omega

theorem rti_lt1 (r : RM) (src rm : BV) (hx : src.w = sp.width) (wx : src.Wf) (w : Nat)
    (hw : 3 ≤ w) (hrm : rm = ⟨w, rmCode r⟩)
    (hns : (isnan sp src || isinf sp src || isZero src) = false)
    (hE : src.expo sp < sp.bias) :
    dec sp (rtiResult sp src rm) = rtiSpec sp r (dec sp src) := by
  obtain ⟨hmx, hnz, hdec⟩ := nonspecial sp src hx hns
  have hK := split_fields sp src
  have hFlt : src.frac sp < 2 ^ sp.f := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨hone, -, -⟩ := one_key sp
  have hlt : src.v % 2 ^ (sp.f + sp.e) < onePacked sp := by
    have : 2 ^ sp.f * (src.expo sp + 1) ≤ 2 ^ sp.f * sp.bias := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at this
    omega
  have hW1 : onePacked sp < 2 ^ sp.width := by
    have := onePacked_lt sp
    have : 2 ^ (sp.f + sp.e) < 2 ^ sp.width := Nat.pow_lt_pow_right (by decide) (by unfold FSpec.width; omega)
    omega
  have hW2 : halfPacked sp < 2 ^ sp.width := by
    have := halfPacked_lt sp
    have : 2 ^ (sp.f + sp.e) < 2 ^ sp.width := Nat.pow_lt_pow_right (by decide) (by unfold FSpec.width; omega)
    omega
  have habs : BV.ult ⟨sp.width, src.v % 2 ^ (sp.f + sp.e)⟩ ⟨sp.width, onePacked sp⟩ = true := by
    unfold BV.ult; simpa using hlt
  unfold rtiResult
  simp only []
  rw [hsrc sp src hx wx, hmag sp src hx, ofNat_eq_mk _ _ hW1, ofNat_eq_mk _ _ hW2]
  simp only [habs, ite_true, Bool.not_true, Bool.false_and]
  -- the sign bit survives, the rest is cleared
  have hmask : src.band (BV.ofNat sp.width (2 ^ (sp.width - 1) - 1)).bnot =
      ⟨sp.width, (src.sgn sp).toNat * 2 ^ (sp.f + sp.e)⟩ := by
    have hm : 2 ^ (sp.width - 1) - 1 < 2 ^ sp.width := by
      have := Nat.two_pow_pos (sp.width - 1)
      have : 2 ^ (sp.width - 1) < 2 ^ sp.width :=
        Nat.pow_lt_pow_right (by decide) (by unfold FSpec.width; omega)
      omega
    rw [ofNat_eq_mk _ _ hm]
    unfold BV.bnot BV.band
    simp only [BV.mk.injEq]
    rw [hx]
    refine ⟨rfl, ?_⟩
    rw [Nat.mod_eq_of_lt hm]
    have hv : src.v < 2 ^ sp.width := by have := wx; unfold BV.Wf at this; rw [hx] at this; exact this
    rw [and_clear_low src.v (sp.width - 1) sp.width hv (by unfold FSpec.width; omega)]
    have hw1 : sp.width - 1 = sp.f + sp.e := by unfold FSpec.width; omega
    rw [hw1, vdiv sp src hx wx, Nat.mul_comm]
  have hsg : signBit src = src.sgn sp := signBit_eq sp src hx
  -- the rounding decision
  have hN0 : scaledMag sp.f (src.expo sp) (src.frac sp) ≠ 0 := by
    intro h0
    rw [scaledMag_eq_zero] at h0
    apply hnz; rw [hK, h0.2, h0.1]; simp
  obtain ⟨Eh, Fh, hFh, hEh, hkh, hmh⟩ := half_key sp
  have hdd : sp.bias + sp.f - 1 - 1 = sp.bias + sp.f - 2 := by omega
  have hd1 : 1 ≤ sp.bias + sp.f - 1 := by have := one_le_bias sp; have := sp.hf; omega
  have hhalf : ({ w := sp.width, v := src.v % 2 ^ (sp.f + sp.e) } : BV).uge
      { w := sp.width, v := halfPacked sp } =
      decide (2 ^ (sp.bias + sp.f - 1 - 1) ≤ scaledMag sp.f (src.expo sp) (src.frac sp)) := by
    unfold BV.uge
    rw [hdd, ← hmh]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have := scaledMag_lt_iff (E1 := src.expo sp) (E2 := Eh) hFlt hFh
    rw [hK, hkh]
    omega
  have hstick : decide (({ w := sp.width, v := src.v % 2 ^ (sp.f + sp.e) } : BV) ≠
      { w := sp.width, v := halfPacked sp }) =
      decide (scaledMag sp.f (src.expo sp) (src.frac sp) ≠ 2 ^ (sp.bias + sp.f - 1 - 1)) := by
    rw [hdd, ← hmh]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, ne_eq, BV.mk.injEq, true_and]
    have := scaledMag_eq_iff (E1 := src.expo sp) (E2 := Eh) hFlt hFh
    rw [hK, hkh]
    omega
  rw [hmask, hhalf, hstick, hsg]
  have hinc := roundUpB_lt1 r rm w hw hrm (src.sgn sp)
    (scaledMag sp.f (src.expo sp) (src.frac sp)) (sp.bias + sp.f - 1) hd1 (Nat.pos_of_ne_zero hN0)
  rw [hinc]
  -- the specification
  have hNlt : scaledMag sp.f (src.expo sp) (src.frac sp) < 2 ^ (sp.bias + sp.f - 1) := by
    have h1 := scaledMag_lt_pow sp.f (src.expo sp) (src.frac sp) hFlt
    have h2 : 2 ^ (sp.f + src.expo sp) ≤ 2 ^ (sp.bias + sp.f - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hq := qmin_neg sp
  have hspec : rtiSpec sp r (dec sp src) =
      (if (roundUp r (src.sgn sp) 0 (scaledMag sp.f (src.expo sp) (src.frac sp))
              (sp.bias + sp.f - 1)).toNat * 2 ^ (sp.bias + sp.f - 1) ≤ sp.maxN
        then FVal.fin (src.sgn sp) ((roundUp r (src.sgn sp) 0
              (scaledMag sp.f (src.expo sp) (src.frac sp)) (sp.bias + sp.f - 1)).toNat *
              2 ^ (sp.bias + sp.f - 1))
        else FVal.inf (src.sgn sp)) := by
    rw [hdec]
    have hn : ¬ (0 ≤ sp.qmin) := by omega
    simp only [rtiSpec, rtiMag, hn, ite_false, neg_qmin sp, Nat.div_eq_of_lt hNlt,
      Nat.mod_eq_of_lt hNlt, Nat.zero_add]
  rw [hspec]
  obtain ⟨-, hb, hsb⟩ := one_key sp
  have hmaxN := scaledMag_le_maxN sp sp.bias 0 hb (Nat.two_pow_pos _)
  rw [hsb] at hmaxN
  have hsign : ∀ (a : BV) (K : Nat), a.w = sp.width → K < 2 ^ (sp.f + sp.e) →
      a.v = K + 2 ^ (sp.f + sp.e) * (src.sgn sp).toNat →
      dec sp a = if K / 2 ^ sp.f = sp.maxExp then
          (if K % 2 ^ sp.f = 0 then FVal.inf (src.sgn sp) else FVal.nan)
        else FVal.fin (src.sgn sp) (scaledMag sp.f (K / 2 ^ sp.f) (K % 2 ^ sp.f)) := by
    intro a K ha hK hv
    obtain ⟨e1, e2, e3⟩ := fields_of_key sp a K (src.sgn sp) hK hv
    rw [dec_eq sp a ha, e1, e2, e3]
  have hsv : (src.sgn sp).toNat * 2 ^ (sp.f + sp.e) < 2 ^ sp.width := by
    cases src.sgn sp <;> simp [FSpec.width, Nat.pow_succ] <;> have := Nat.two_pow_pos (sp.f + sp.e) <;> omega
  cases hc : roundUp r (src.sgn sp) 0 (scaledMag sp.f (src.expo sp) (src.frac sp)) (sp.bias + sp.f - 1)
  · -- no round up: signed zero
    simp only [Bool.false_eq_true, ite_false, Bool.toNat_false, Nat.zero_mul,
      Nat.zero_le, ite_true]
    unfold BV.extractbits
    simp only [Nat.pow_zero, Nat.div_one]
    have hv : (src.sgn sp).toNat * 2 ^ (sp.f + sp.e) % 2 ^ sp.width =
        0 + 2 ^ (sp.f + sp.e) * (src.sgn sp).toNat := by
      rw [Nat.mod_eq_of_lt hsv, Nat.zero_add, Nat.mul_comm]
    have := hsign ⟨sp.width, (src.sgn sp).toNat * 2 ^ (sp.f + sp.e) % 2 ^ sp.width⟩ 0 rfl
      (Nat.two_pow_pos _) hv
    rw [this]
    have hm := maxExp_pos sp
    have hm0 : ¬ (0 = sp.maxExp) := by omega
    simp [scaledMag, hm0]
  · -- round up: signed one
    simp only [ite_true, Bool.toNat_true, Nat.one_mul, hmaxN]
    unfold BV.add BV.extractbits
    simp only [Nat.pow_zero, Nat.div_one]
    have hlt2 : (src.sgn sp).toNat * 2 ^ (sp.f + sp.e) + onePacked sp < 2 ^ sp.width := by
      have := onePacked_lt sp
      have h2 : 2 ^ sp.width = 2 * 2 ^ (sp.f + sp.e) := by unfold FSpec.width; rw [Nat.pow_succ']
      cases src.sgn sp <;> simp <;> omega
    have hv : ((src.sgn sp).toNat * 2 ^ (sp.f + sp.e) + onePacked sp) % 2 ^ sp.width =
        onePacked sp + 2 ^ (sp.f + sp.e) * (src.sgn sp).toNat := by
      rw [Nat.mod_eq_of_lt hlt2, Nat.add_comm, Nat.mul_comm (2 ^ (sp.f + sp.e))]
    have := hsign ⟨sp.width, ((src.sgn sp).toNat * 2 ^ (sp.f + sp.e) + onePacked sp) % 2 ^ sp.width⟩
      (onePacked sp) rfl (onePacked_lt sp) hv
    rw [Nat.mod_mod, this]
    have e1 : onePacked sp / 2 ^ sp.f = sp.bias := by
      rw [hone, Nat.zero_add, Nat.mul_comm, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    have e2 : onePacked sp % 2 ^ sp.f = 0 := by
      rw [hone, Nat.zero_add, Nat.mul_comm]; exact Nat.mul_mod_left _ _
    rw [e1, e2, hsb]
    have hbm : ¬ (sp.bias = sp.maxExp) := by omega
    simp [hbm]

/-- The pattern of a value of at least one, rounded in place at bit `a + 1`:
its meaning, in the shape of `rtiSpec`. -/
theorem ge1_dec (X : BV) (hXw : X.w = sp.width) (E F : Nat) (s : Bool) (a c : Nat)
    (hF : F < 2 ^ sp.f) (hE1 : 1 ≤ E) (hEm : E < sp.maxExp) (hdr : a + 1 ≤ sp.f)
    (hd : sp.bias + sp.f - 1 = a + 1 + (E - 1)) (hc : c ≤ 1)
    (hXv : X.v = (((F + 2 ^ sp.f * E) - F % 2 ^ (a + 1) + c * 2 ^ (a + 1)) +
      2 ^ (sp.f + sp.e) * s.toNat) % 2 ^ sp.width) :
    dec sp X =
      if ((2 ^ sp.f + F) / 2 ^ (a + 1) + c) * 2 ^ (sp.bias + sp.f - 1) ≤ sp.maxN then
        FVal.fin s (((2 ^ sp.f + F) / 2 ^ (a + 1) + c) * 2 ^ (sp.bias + sp.f - 1))
      else FVal.inf s := by
  have hEmax : E + 1 ≤ 2 ^ sp.e - 1 := by
    have : sp.maxExp = 2 ^ sp.e - 1 := rfl
    omega
  obtain ⟨E1, F1, hK1, hF1, hE1', hcases⟩ :=
    rti_arith sp.f sp.e E F (a + 1) c hF hE1 hEmax (by omega) hdr hc
  have hKlt : F1 + 2 ^ sp.f * E1 < 2 ^ (sp.f + sp.e) := by
    rw [Nat.pow_add]
    have hp := Nat.two_pow_pos sp.f
    have : 2 ^ sp.f * (E1 + 1) ≤ 2 ^ sp.f * 2 ^ sp.e := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at this
    omega
  rw [hK1] at hXv
  have hlt2 : F1 + 2 ^ sp.f * E1 + 2 ^ (sp.f + sp.e) * s.toNat < 2 ^ sp.width := by
    have h2 : 2 ^ sp.width = 2 * 2 ^ (sp.f + sp.e) := by unfold FSpec.width; rw [Nat.pow_succ']
    cases s <;> simp <;> omega
  rw [Nat.mod_eq_of_lt hlt2] at hXv
  obtain ⟨e1, e2, e3⟩ := fields_of_key sp X (F1 + 2 ^ sp.f * E1) s hKlt hXv
  have hdivF : (F1 + 2 ^ sp.f * E1) / 2 ^ sp.f = E1 := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hF1]; omega
  have hmodF : (F1 + 2 ^ sp.f * E1) % 2 ^ sp.f = F1 := by
    rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hF1
  rw [hdivF] at e2
  rw [hmodF] at e3
  rw [dec_eq sp X hXw, e1, e2, e3]
  have hpw : 2 ^ (sp.bias + sp.f - 1) = 2 ^ (a + 1 + (E - 1)) := by rw [hd]
  have hpw' : a + 1 + (E - 1) = a + 1 + E - 1 := by omega
  rcases hcases with ⟨hE1e, hm⟩ | ⟨hE1e, hF0, hm⟩
  · subst hE1e
    have hle := scaledMag_le_maxN sp E1 F1 hEm hF1
    have hne : ¬ (E1 = sp.maxExp) := by omega
    rw [hm, ← hpw' ] at hle
    simp only [hne, ite_false]
    rw [hd, hm, ← hpw'] at *
    simp [hle]
  · have hT : ((2 ^ sp.f + F) / 2 ^ (a + 1) + c) * 2 ^ (sp.bias + sp.f - 1) =
        scaledMag sp.f E1 F1 := by
      rw [hm, hpw, hpw']
    rw [hT]
    by_cases hE1m : E1 = sp.maxExp
    · have hlt := finite_lt_inf sp (E := sp.maxExp - 1) (F := 2 ^ sp.f - 1)
        (by have := Nat.two_pow_pos sp.f; omega) (by have := maxExp_pos sp; omega)
        (by unfold FSpec.maxExp; have := Nat.two_pow_pos sp.e; omega)
      have hmaxN : sp.maxN = scaledMag sp.f (sp.maxExp - 1) (2 ^ sp.f - 1) := rfl
      simp [hE1m, hF0]
      rw [hmaxN]; exact hlt
    · have hlt : E1 < sp.maxExp := by
        have : sp.maxExp = 2 ^ sp.e - 1 := rfl
        omega
      have := scaledMag_le_maxN sp E1 F1 hlt hF1
      simp [hE1m]
      exact this

/-- The specification at a value of at least one. -/
theorem spec_ge1 (r : RM) (s : Bool) (E F a : Nat) (hE1 : 1 ≤ E)
    (hd : sp.bias + sp.f - 1 = a + 1 + (E - 1)) :
    rtiSpec sp r (FVal.fin s (scaledMag sp.f E F)) =
      if ((2 ^ sp.f + F) / 2 ^ (a + 1) +
          (roundUp r s ((2 ^ sp.f + F) / 2 ^ (a + 1)) ((2 ^ sp.f + F) % 2 ^ (a + 1)) (a + 1)).toNat) *
            2 ^ (sp.bias + sp.f - 1) ≤ sp.maxN then
        FVal.fin s (((2 ^ sp.f + F) / 2 ^ (a + 1) +
          (roundUp r s ((2 ^ sp.f + F) / 2 ^ (a + 1)) ((2 ^ sp.f + F) % 2 ^ (a + 1)) (a + 1)).toNat) *
            2 ^ (sp.bias + sp.f - 1))
      else FVal.inf s := by
  have hq := qmin_neg sp
  have hn : ¬ (0 ≤ sp.qmin) := by omega
  have hN : scaledMag sp.f E F = (2 ^ sp.f + F) * 2 ^ (E - 1) := by
    unfold scaledMag; simp [Nat.pos_iff_ne_zero.mp hE1]
  have hp := Nat.two_pow_pos (E - 1)
  have hP2 : 2 ^ (sp.bias + sp.f - 1) = 2 ^ (a + 1) * 2 ^ (E - 1) := by rw [hd, Nat.pow_add]
  simp only [rtiSpec, rtiMag, hn, ite_false, neg_qmin sp, hN, hP2,
    Nat.mul_div_mul_right _ _ hp, Nat.mul_mod_mul_right]
  have hs := roundUp_scale r s ((2 ^ sp.f + F) / 2 ^ (a + 1)) ((2 ^ sp.f + F) % 2 ^ (a + 1))
    (a + 1) (E - 1) (by omega)
  rw [← hd] at hs
  rw [hs, ← hP2]

theorem rti_ge1 (r : RM) (src rm : BV) (hx : src.w = sp.width) (wx : src.Wf) (w : Nat)
    (hw : 3 ≤ w) (hrm : rm = ⟨w, rmCode r⟩)
    (hns : (isnan sp src || isinf sp src || isZero src) = false)
    (hge : sp.bias ≤ src.expo sp) (hlt : src.expo sp - sp.bias < sp.f) :
    dec sp (rtiResult sp src rm) = rtiSpec sp r (dec sp src) := by
  obtain ⟨hmx, hnz, hdec⟩ := nonspecial sp src hx hns
  have hb1 := one_le_bias sp
  have hE0 : src.expo sp ≠ 0 := by omega
  have hex' : src.expo' sp = src.expo sp := by unfold BV.expo'; simp [hE0]
  obtain ⟨a, ha⟩ : ∃ a, sp.f = a + 1 + (src.expo sp - sp.bias) :=
    ⟨sp.f - (src.expo sp - sp.bias) - 1, by omega⟩
  have hdrop : (BV.resize true ((BV.ofNat (max sp.e (addressBits sp.f) + 2) sp.f).sub
      (rtiExponent sp src)) sp.width).v = a + 1 := by
    have := drop_v sp src (by rw [hex']; exact hge) (by rw [hex']; exact hlt)
    rw [hex'] at this
    exact this.trans (by omega)
  have hK := split_fields sp src
  have hFlt : src.frac sp < 2 ^ sp.f := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨hone, -, -⟩ := one_key sp
  have hge1 : ¬ (src.v % 2 ^ (sp.f + sp.e) < onePacked sp) := by
    have : 2 ^ sp.f * sp.bias ≤ 2 ^ sp.f * src.expo sp := Nat.mul_le_mul_left _ hge
    omega
  have hW1 : onePacked sp < 2 ^ sp.width := by
    have := onePacked_lt sp
    have : 2 ^ (sp.f + sp.e) < 2 ^ sp.width := Nat.pow_lt_pow_right (by decide) (by unfold FSpec.width; omega)
    omega
  have hW2 : halfPacked sp < 2 ^ sp.width := by
    have := halfPacked_lt sp
    have : 2 ^ (sp.f + sp.e) < 2 ^ sp.width := Nat.pow_lt_pow_right (by decide) (by unfold FSpec.width; omega)
    omega
  have habs : BV.ult ⟨sp.width, src.v % 2 ^ (sp.f + sp.e)⟩ ⟨sp.width, onePacked sp⟩ = false := by
    unfold BV.ult; simpa using hge1
  unfold rtiResult
  simp only []
  rw [hsrc sp src hx wx, hmag sp src hx, ofNat_eq_mk _ _ hW1, ofNat_eq_mk _ _ hW2, hdrop]
  simp only [habs, Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and]
  have hWf : a + 1 ≤ sp.f := by omega
  have hwW : sp.f < sp.width := by unfold FSpec.width; omega
  have hWw : 2 ^ (a + 1) < 2 ^ sp.width := Nat.pow_lt_pow_right (by decide) (by omega)
  have hh := Nat.two_pow_pos a
  have hP : 2 ^ (a + 1) = 2 * 2 ^ a := Nat.pow_succ'
  have h1W : 1 < 2 ^ sp.width := by
    have : 2 ^ 1 ≤ 2 ^ sp.width := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hU : (BV.ofNat sp.width 1).shl (a + 1) = ⟨sp.width, 2 ^ (a + 1)⟩ := by
    rw [ofNat_eq_mk _ _ h1W]; unfold BV.shl
    simp only [Nat.one_mul, BV.mk.injEq, true_and]; exact Nat.mod_eq_of_lt hWw
  have hL : (⟨sp.width, 2 ^ (a + 1)⟩ : BV).sub (BV.ofNat sp.width 1) =
      ⟨sp.width, 2 ^ (a + 1) - 1⟩ := by
    rw [ofNat_eq_mk _ _ h1W]; unfold BV.sub
    simp only [BV.mk.injEq, true_and]
    rw [Nat.mod_eq_of_lt h1W,
      show 2 ^ (a + 1) + (2 ^ sp.width - 1) = (2 ^ (a + 1) - 1) + 2 ^ sp.width by omega,
      Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  have hU1 : (⟨sp.width, 2 ^ (a + 1)⟩ : BV).lshr 1 = ⟨sp.width, 2 ^ a⟩ := by
    unfold BV.lshr; simp only [BV.mk.injEq, true_and]; omega
  have hL1 : (⟨sp.width, 2 ^ (a + 1) - 1⟩ : BV).lshr 1 = ⟨sp.width, 2 ^ a - 1⟩ := by
    unfold BV.lshr; simp only [BV.mk.injEq, true_and]; omega
  rw [hU, hL, hU1, hL1]
  have hband : ∀ x : Nat, decide (src.band ⟨sp.width, x⟩ ≠ BV.ofNat sp.width 0) =
      decide (src.v &&& x ≠ 0) := by
    intro x
    rw [ofNat_eq_mk _ _ (Nat.two_pow_pos _)]
    unfold BV.band
    rw [hx]
    exact Bool.eq_iff_iff.mpr (by simp [BV.mk.injEq])
  simp only [hband]
  have hb1 : decide (src.v &&& 2 ^ (a + 1) ≠ 0) = decide (src.v / 2 ^ (a + 1) % 2 = 1) :=
    decide_eq_decide.mpr (and_pow_ne_zero _ _)
  have hb2 : decide (src.v &&& 2 ^ a ≠ 0) = decide (src.v / 2 ^ a % 2 = 1) :=
    decide_eq_decide.mpr (and_pow_ne_zero _ _)
  have hb3 : decide (src.v &&& (2 ^ a - 1) ≠ 0) = decide (src.v % 2 ^ a ≠ 0) := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
  simp only [hb1, hb2, hb3]
  -- the bits of the pattern are the bits of the significand
  have hsv := vdiv sp src hx wx
  have hv : src.v = src.frac sp + 2 ^ sp.f * src.expo sp + 2 ^ (sp.f + sp.e) * (src.sgn sp).toNat := by
    have := value_split sp src hx wx
    rw [hK] at this
    omega
  have hodd : sp.bias % 2 = 1 := by
    have h := bias_k sp (sp.e - 1) (by have := sp.he; omega)
    have : 2 ^ (sp.e - 1) % 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, sp.e - 1 = k + 1 := ⟨sp.e - 2, by have := sp.he; omega⟩
      rw [hk, Nat.pow_succ']; omega
    omega
  obtain ⟨g1, g2, g3, g4⟩ := ge1_bits sp.f sp.e (src.expo sp) (src.frac sp) (src.sgn sp).toNat a
    (src.expo sp - sp.bias) ha (by have := sp.he; omega) hFlt
    (fun h0 => by have : src.expo sp = sp.bias := by omega
                  rw [this]; exact hodd)
  rw [← hv] at g1 g2 g3 g4
  rw [g1, g2, g3]
  have hmodmod : (2 ^ sp.f + src.frac sp) % 2 ^ a =
      ((2 ^ sp.f + src.frac sp) % 2 ^ (a + 1)) % 2 ^ a := by
    rw [Nat.mod_mod_of_dvd]; exact Nat.pow_dvd_pow 2 (by omega)
  have hr' : (2 ^ sp.f + src.frac sp) % 2 ^ (a + 1) < 2 ^ (a + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hsg : signBit src = src.sgn sp := signBit_eq sp src hx
  rw [hmodmod, hsg]
  have hinc := roundUpB_ge1 r rm w hw hrm (src.sgn sp) ((2 ^ sp.f + src.frac sp) / 2 ^ (a + 1))
    ((2 ^ sp.f + src.frac sp) % 2 ^ (a + 1)) a hr'
  rw [hinc]
  have hmask : src.band (⟨sp.width, 2 ^ (a + 1) - 1⟩ : BV).bnot =
      ⟨sp.width, src.v / 2 ^ (a + 1) * 2 ^ (a + 1)⟩ := by
    have hm : 2 ^ (a + 1) - 1 % 2 ^ sp.width = 2 ^ (a + 1) - 1 := by rw [Nat.mod_eq_of_lt h1W]
    unfold BV.bnot BV.band
    simp only [BV.mk.injEq]
    rw [hx]
    refine ⟨rfl, ?_⟩
    have hv' : src.v < 2 ^ sp.width := by have := wx; unfold BV.Wf at this; rw [hx] at this; exact this
    have := and_clear_low src.v (a + 1) sp.width hv' (by omega)
    rw [Nat.mod_eq_of_lt (show 2 ^ (a + 1) - 1 < 2 ^ sp.width by omega)]
    exact this
  rw [hmask]
  -- the specification
  have hd : sp.bias + sp.f - 1 = a + 1 + (src.expo sp - 1) := by omega
  rw [hdec, spec_ge1 sp r (src.sgn sp) (src.expo sp) (src.frac sp) a (by omega) hd]
  have hv' : src.v < 2 ^ sp.width := by have := wx; unfold BV.Wf at this; rw [hx] at this; exact this
  have hdm := Nat.div_add_mod' src.v (2 ^ (a + 1))
  have hFm : src.frac sp % 2 ^ (a + 1) ≤ src.frac sp := Nat.mod_le _ _
  have hEm : src.expo sp < sp.maxExp := by
    have h1 : src.expo sp < 2 ^ sp.e := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h2 : sp.maxExp = 2 ^ sp.e - 1 := rfl
    omega
  have hext : ∀ x : Nat, (⟨sp.width, x⟩ : BV).extractbits 0 sp.width = ⟨sp.width, x % 2 ^ sp.width⟩ := by
    intro x; unfold BV.extractbits; simp
  cases hcb : roundUp r (src.sgn sp) ((2 ^ sp.f + src.frac sp) / 2 ^ (a + 1))
      ((2 ^ sp.f + src.frac sp) % 2 ^ (a + 1)) (a + 1)
  · simp only [Bool.false_eq_true, ite_false, Bool.toNat_false, hext]
    refine (ge1_dec sp _ rfl (src.expo sp) (src.frac sp) (src.sgn sp) a 0 hFlt (by omega) hEm
      hWf hd (by omega) ?_).trans ?_
    · show src.v / 2 ^ (a + 1) * 2 ^ (a + 1) % 2 ^ sp.width = _
      generalize src.v / 2 ^ (a + 1) * 2 ^ (a + 1) = D at hdm ⊢
      rw [g4] at hdm
      congr 1
      rw [hv] at hdm
      generalize 2 ^ sp.f * src.expo sp = X1 at hdm ⊢
      generalize 2 ^ (sp.f + sp.e) * (src.sgn sp).toNat = X2 at hdm ⊢
      omega
    · simp
  · simp only [ite_true, Bool.toNat_true]
    unfold BV.add
    simp only [hext, Nat.mod_mod]
    refine (ge1_dec sp _ rfl (src.expo sp) (src.frac sp) (src.sgn sp) a 1 hFlt (by omega) hEm
      hWf hd (by omega) ?_).trans ?_
    · show (src.v / 2 ^ (a + 1) * 2 ^ (a + 1) + 2 ^ (a + 1)) % 2 ^ sp.width = _
      generalize src.v / 2 ^ (a + 1) * 2 ^ (a + 1) = D at hdm ⊢
      rw [g4] at hdm
      congr 1
      rw [hv] at hdm
      generalize 2 ^ sp.f * src.expo sp = X1 at hdm ⊢
      generalize 2 ^ (sp.f + sp.e) * (src.sgn sp).toNat = X2 at hdm ⊢
      omega
    · simp

theorem roundUp_zero (rm : RM) (neg : Bool) (m0 d : Nat) (_hd : 1 ≤ d) :
    roundUp rm neg m0 0 d = false := by
  have := Nat.two_pow_pos (d - 1)
  cases rm <;> simp [roundUp] <;> omega

/-- Values that are already integral are unchanged: zero, and those with
`E - bias ≥ f`. -/
theorem spec_fixed (r : RM) (s : Bool) (N E F : Nat) (hN : N = scaledMag sp.f E F)
    (hF : F < 2 ^ sp.f) (hE : E < sp.maxExp)
    (hint : N = 0 ∨ (1 ≤ E ∧ sp.f + sp.bias ≤ E)) :
    rtiSpec sp r (FVal.fin s N) = FVal.fin s N := by
  have hq := qmin_neg sp
  have hn : ¬ (0 ≤ sp.qmin) := by omega
  have hd1 : 1 ≤ sp.bias + sp.f - 1 := by have := one_le_bias sp; have := sp.hf; omega
  have hle : N ≤ sp.maxN := by rw [hN]; exact scaledMag_le_maxN sp E F hE hF
  -- N is a multiple of 2^d
  obtain ⟨m, hm⟩ : ∃ m, N = m * 2 ^ (sp.bias + sp.f - 1) := by
    rcases hint with h0 | ⟨hE1, hEf⟩
    · exact ⟨0, by rw [h0]; simp⟩
    · refine ⟨(2 ^ sp.f + F) * 2 ^ (E - 1 - (sp.bias + sp.f - 1)), ?_⟩
      have : N = (2 ^ sp.f + F) * 2 ^ (E - 1) := by
        rw [hN]; unfold scaledMag; simp [Nat.pos_iff_ne_zero.mp hE1]
      rw [this, Nat.mul_assoc, ← Nat.pow_add]
      congr 2; omega
  have hp := Nat.two_pow_pos (sp.bias + sp.f - 1)
  have hdiv : N / 2 ^ (sp.bias + sp.f - 1) = m := by rw [hm]; exact Nat.mul_div_cancel _ hp
  have hmod : N % 2 ^ (sp.bias + sp.f - 1) = 0 := by rw [hm]; exact Nat.mul_mod_left _ _
  simp only [rtiSpec, rtiMag, hn, ite_false, neg_qmin sp, hdiv, hmod,
    roundUp_zero r s m _ hd1, Bool.toNat_false, Nat.add_zero]
  rw [← hm]
  simp [hle]

/-- `round_to_integral(src, rm)` is IEEE roundToIntegral of the value of `src`
in the mode `r` that the operand `rm` holds. -/
theorem roundToIntegral_spec (r : RM) (src rm : BV) (hx : src.w = sp.width) (wx : src.Wf)
    (w : Nat) (hw : 3 ≤ w) (hrm : rm = ⟨w, rmCode r⟩) :
    dec sp (roundToIntegral sp src rm) = rtiSpec sp r (dec sp src) ∧
    (roundToIntegral sp src rm).w = sp.width := by
  have hwid : (rtiResult sp src rm).w = sp.width := rfl
  unfold roundToIntegral
  simp only []
  have hsge : (rtiExponent sp src).sge (BV.ofNat (max sp.e (addressBits sp.f) + 2) sp.f) =
      decide (sp.f + sp.bias ≤ src.expo' sp) := sge_eq sp src
  rw [hsge]
  by_cases hs : (isnan sp src || isinf sp src || isZero src) = true
  · simp only [hs, Bool.true_or, ite_true]
    refine ⟨?_, hx⟩
    have hnan := isnan_spec sp src hx
    have hinf := isinf_spec sp src hx
    have hz := isZero_spec sp src hx
    have hdE := dec_eq sp src hx
    cases hd : dec sp src with
    | nan => rfl
    | inf t => rfl
    | fin t N =>
      rw [hd] at hnan hinf hz
      simp only [FVal.isNaN, FVal.isInf, isZero_fin] at hnan hinf hz
      simp only [hnan, hinf, Bool.false_or, Bool.or_false] at hs
      have hN : N = 0 := by simpa [hz] using hs
      rw [hd] at hdE
      have hEm : src.expo sp ≠ sp.maxExp := by
        intro he; simp only [he, ite_true] at hdE; split at hdE <;> cases hdE
      have hEm' : src.expo sp < sp.maxExp := by
        have h1 : src.expo sp < 2 ^ sp.e := Nat.mod_lt _ (Nat.two_pow_pos _)
        have h2 : sp.maxExp = 2 ^ sp.e - 1 := rfl
        omega
      simp only [hEm, ite_false] at hdE
      obtain ⟨-, hdN⟩ := FVal.fin.inj hdE
      rw [hN]
      exact (spec_fixed sp r t 0 (src.expo sp) (src.frac sp) (by rw [← hdN, hN]) (Nat.mod_lt _ (Nat.two_pow_pos _)) hEm'
        (Or.inl rfl)).symm
  · have hs' : (isnan sp src || isinf sp src || isZero src) = false := by simpa using hs
    obtain ⟨hmx, hnz, hdec⟩ := nonspecial sp src hx hs'
    have hEm : src.expo sp < sp.maxExp := by
      have h1 : src.expo sp < 2 ^ sp.e := Nat.mod_lt _ (Nat.two_pow_pos _)
      have h2 : sp.maxExp = 2 ^ sp.e - 1 := rfl
      omega
    have hb1 := one_le_bias sp
    have hfw := sp.hf
    simp only [hs', Bool.false_or]
    by_cases hg : sp.f + sp.bias ≤ src.expo' sp
    · simp only [hg, decide_true, ite_true]
      refine ⟨?_, hx⟩
      have hE0 : src.expo sp ≠ 0 := by
        intro h0; unfold BV.expo' at hg; simp [h0] at hg; omega
      have hex' : src.expo' sp = src.expo sp := by unfold BV.expo'; simp [hE0]
      rw [hex'] at hg
      rw [hdec]
      exact (spec_fixed sp r _ _ (src.expo sp) (src.frac sp) rfl (Nat.mod_lt _ (Nat.two_pow_pos _)) hEm
        (Or.inr ⟨by omega, hg⟩)).symm
    · simp only [hg, decide_false, Bool.false_eq_true, ite_false]
      refine ⟨?_, hwid⟩
      by_cases hE : src.expo sp < sp.bias
      · exact rti_lt1 sp r src rm hx wx w hw hrm hs' hE
      · have hge : sp.bias ≤ src.expo sp := by omega
        have hE0 : src.expo sp ≠ 0 := by omega
        have hex' : src.expo' sp = src.expo sp := by unfold BV.expo'; simp [hE0]
        rw [hex'] at hg
        exact rti_ge1 sp r src rm hx wx w hw hrm hs' hge (by omega)

end FloatBv
