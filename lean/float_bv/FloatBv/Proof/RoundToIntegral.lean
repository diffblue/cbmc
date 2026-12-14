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
    (s : Bool) (N d : Nat) (hd : 1 ≤ d) (hN : 0 < N) :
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
    simp [hbm, hsb]

end FloatBv
