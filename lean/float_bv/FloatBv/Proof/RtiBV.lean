/-
Module: the exponent arithmetic of `round_to_integral`

The signed exponent `exponent = (E == 0 ? 1 : E) - bias`, computed in `XW`
bits, `XW = max(e, address_bits(f)) + 2`, its comparison with `f`, and the
shift distance `drop = f - exponent`.
-/

import FloatBv.Impl.RoundToIntegral
import FloatBv.Proof.Relation
import FloatBv.Proof.ToInteger

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

theorem addressBitsLoop_le (size fuel r x : Nat) (hx : x = 2 ^ r) :
    addressBitsLoop size fuel r x ≤ max r size := by
  induction fuel generalizing r x with
  | zero => simp only [addressBitsLoop]; omega
  | succ fuel ih =>
    simp only [addressBitsLoop]
    by_cases h : x < size
    · simp only [h, ite_true]
      have := ih (r + 1) (2 * x) (by rw [Nat.pow_succ', hx])
      have hr : r < 2 ^ r := Nat.lt_two_pow_self
      omega
    · simp only [h, ite_false]; omega

theorem addressBits_le (size : Nat) (h : 1 ≤ size) : addressBits size ≤ size := by
  have := addressBitsLoop_le size size 1 2 rfl
  unfold addressBits; omega

/-- The width of the exponent type. -/
def xw : Nat := max sp.e (addressBits sp.f) + 2

theorem xw_ge_e : sp.e + 2 ≤ xw sp := by unfold xw; omega

theorem xw_le_width : xw sp ≤ sp.width := by
  have := addressBits_le sp.f sp.hf
  have := sp.he
  have := sp.hf
  unfold xw FSpec.width; omega

theorem f_lt_half_xw : sp.f < 2 ^ (xw sp - 1) := by
  have h1 := addressBits_spec sp.f
  have h2 : 2 ^ (addressBits sp.f + 1) ≤ 2 ^ (xw sp - 1) :=
    Nat.pow_le_pow_right (by decide) (by unfold xw; omega)
  rw [Nat.pow_succ'] at h2
  have := Nat.two_pow_pos (addressBits sp.f)
  omega

theorem e_lt_half_xw : 2 ^ sp.e < 2 ^ (xw sp - 1) :=
  Nat.pow_lt_pow_right (by decide) (by have := xw_ge_e sp; omega)

/-- The biased exponent field, with `0` read as `1`. -/
def BV.expo' (a : BV) : Nat := if a.expo sp = 0 then 1 else a.expo sp

theorem rtiExponent_eq (src : BV) :
    rtiExponent sp src = ⟨xw sp, (src.expo' sp + 2 ^ xw sp - sp.bias) % 2 ^ xw sp⟩ := by
  have hE : src.expo sp < 2 ^ sp.e := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hx1 := xw_ge_e sp
  have hpe : 2 ^ sp.e < 2 ^ xw sp := Nat.pow_lt_pow_right (by decide) (by omega)
  have hb : sp.bias < 2 ^ sp.e := by
    unfold FSpec.bias
    have : 2 ^ (sp.e - 1) < 2 ^ sp.e := Nat.pow_lt_pow_right (by decide) (by have := sp.he; omega)
    omega
  have hge : getExponent sp src = ⟨sp.e, src.expo sp⟩ := rfl
  have e0 : BV.ofNat sp.e 0 = ⟨sp.e, 0⟩ := by unfold BV.ofNat; simp
  have eb : BV.ofNat (xw sp) sp.bias = ⟨xw sp, sp.bias⟩ := by
    unfold BV.ofNat; simp only [BV.mk.injEq, true_and]; exact Nat.mod_eq_of_lt (by omega)
  have e1 : BV.ofNat (xw sp) 1 = ⟨xw sp, 1⟩ := by
    unfold BV.ofNat; simp only [BV.mk.injEq, true_and]
    have : 2 ^ 1 ≤ 2 ^ xw sp := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mod_eq_of_lt (by omega)
  unfold rtiExponent BV.expo'
  change (if decide (getExponent sp src = BV.ofNat sp.e 0) = true then BV.ofNat (xw sp) 1
    else (getExponent sp src).resize false (xw sp)).sub (BV.ofNat (xw sp) sp.bias) = _
  rw [hge, e0, eb]
  by_cases h0 : src.expo sp = 0
  · simp only [h0, decide_true, ite_true]
    rw [e1]
    unfold BV.sub
    simp only [BV.mk.injEq, true_and]
    rw [Nat.mod_eq_of_lt (show sp.bias < 2 ^ xw sp by omega)]
    congr 1; omega
  · have : (decide ((⟨sp.e, src.expo sp⟩ : BV) = ⟨sp.e, 0⟩)) = false := by
      simp [BV.mk.injEq, h0]
    simp only [this, Bool.false_eq_true, ite_false, h0]
    have hr : BV.resize false ⟨sp.e, src.expo sp⟩ (xw sp) = ⟨xw sp, src.expo sp⟩ := by
      unfold BV.resize
      have : ¬ (xw sp ≤ sp.e) := by omega
      simp [this]
    rw [hr]
    unfold BV.sub
    simp only [BV.mk.injEq, true_and]
    rw [Nat.mod_eq_of_lt (show sp.bias < 2 ^ xw sp by omega)]
    congr 1; omega

theorem bias_lt_e (sp : FSpec) : sp.bias < 2 ^ sp.e := by
  unfold FSpec.bias
  have : 2 ^ (sp.e - 1) < 2 ^ sp.e := Nat.pow_lt_pow_right (by decide) (by have := sp.he; omega)
  have := Nat.two_pow_pos (sp.e - 1)
  omega

theorem two_pow_xw (sp : FSpec) : 2 ^ xw sp = 2 * 2 ^ (xw sp - 1) := by
  have hk : xw sp = (xw sp - 1) + 1 := by have := xw_ge_e sp; omega
  generalize xw sp - 1 = k at hk ⊢
  rw [hk, Nat.pow_succ']

theorem expo'_lt (src : BV) : src.expo' sp < 2 ^ sp.e := by
  unfold BV.expo'
  have hE : src.expo sp < 2 ^ sp.e := Nat.mod_lt _ (Nat.two_pow_pos _)
  have : 2 ^ 1 ≤ 2 ^ sp.e := Nat.pow_le_pow_right (by decide) (by have := sp.he; omega)
  split <;> omega

theorem exp_nonneg (src : BV) (h : sp.bias ≤ src.expo' sp) :
    (rtiExponent sp src).v = src.expo' sp - sp.bias ∧ (rtiExponent sp src).isNeg = false := by
  have hE := expo'_lt sp src
  have hb := bias_lt_e sp
  have h2 := two_pow_xw sp
  have hH := e_lt_half_xw sp
  rw [rtiExponent_eq]
  have hv : (src.expo' sp + 2 ^ xw sp - sp.bias) % 2 ^ xw sp = src.expo' sp - sp.bias := by
    rw [show src.expo' sp + 2 ^ xw sp - sp.bias = (src.expo' sp - sp.bias) + 2 ^ xw sp by omega,
      Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hv, ?_⟩
  unfold BV.isNeg
  simp only [hv]
  simp only [decide_eq_false_iff_not]
  omega

theorem exp_neg (src : BV) (h : src.expo' sp < sp.bias) :
    (rtiExponent sp src).v = 2 ^ xw sp - (sp.bias - src.expo' sp) ∧
      (rtiExponent sp src).isNeg = true := by
  have hE := expo'_lt sp src
  have hb := bias_lt_e sp
  have h2 := two_pow_xw sp
  have hH := e_lt_half_xw sp
  rw [rtiExponent_eq]
  have hv : (src.expo' sp + 2 ^ xw sp - sp.bias) % 2 ^ xw sp = 2 ^ xw sp - (sp.bias - src.expo' sp) := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨hv, ?_⟩
  unfold BV.isNeg
  simp only [hv, decide_eq_true_eq]
  have := xw_ge_e sp
  omega

theorem ofNat_f (sp : FSpec) :
    BV.ofNat (xw sp) sp.f = ⟨xw sp, sp.f⟩ ∧ (BV.ofNat (xw sp) sp.f).isNeg = false ∧
      (BV.ofNat (xw sp) sp.f).toInt = sp.f := by
  have hH := f_lt_half_xw sp
  have h2 := two_pow_xw sp
  have h1 : BV.ofNat (xw sp) sp.f = ⟨xw sp, sp.f⟩ := by
    unfold BV.ofNat; simp only [BV.mk.injEq, true_and]; exact Nat.mod_eq_of_lt (by omega)
  have h3 : (BV.ofNat (xw sp) sp.f).isNeg = false := by
    rw [h1]; unfold BV.isNeg; simp only [decide_eq_false_iff_not]; omega
  exact ⟨h1, h3, by rw [toInt_nonneg _ h3, h1]⟩

theorem sge_eq (src : BV) :
    (rtiExponent sp src).sge (BV.ofNat (xw sp) sp.f) = decide (sp.f + sp.bias ≤ src.expo' sp) := by
  obtain ⟨-, -, hf⟩ := ofNat_f sp
  unfold BV.sge
  rw [hf]
  by_cases h : sp.bias ≤ src.expo' sp
  · obtain ⟨hv, hn⟩ := exp_nonneg sp src h
    rw [toInt_nonneg _ hn, hv]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)
  · obtain ⟨hv, hn⟩ := exp_neg sp src (by omega)
    have hlt := (isNeg_iff _ (by rw [rtiExponent_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _))).mp hn
    have := sp.hf
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)

theorem drop_v (src : BV) (hge : sp.bias ≤ src.expo' sp) (hlt : src.expo' sp - sp.bias < sp.f) :
    (((BV.ofNat (xw sp) sp.f).sub (rtiExponent sp src)).resize true sp.width).v =
      sp.f - (src.expo' sp - sp.bias) := by
  obtain ⟨hv, hn⟩ := exp_nonneg sp src hge
  obtain ⟨h1, -, -⟩ := ofNat_f sp
  have hH := f_lt_half_xw sp
  have h2 := two_pow_xw sp
  have hsub : ((BV.ofNat (xw sp) sp.f).sub (rtiExponent sp src)) =
      ⟨xw sp, sp.f - (src.expo' sp - sp.bias)⟩ := by
    rw [h1]; unfold BV.sub
    simp only [BV.mk.injEq, true_and]
    have hE := expo'_lt sp src
    have hb := bias_lt_e sp
    have := e_lt_half_xw sp
    rw [hv, Nat.mod_eq_of_lt (show src.expo' sp - sp.bias < 2 ^ xw sp by omega)]
    rw [show sp.f + (2 ^ xw sp - (src.expo' sp - sp.bias)) =
        (sp.f - (src.expo' sp - sp.bias)) + 2 ^ xw sp by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hsub]
  unfold BV.resize
  have hW := xw_le_width sp
  by_cases hc : sp.width ≤ xw sp
  · have : sp.width = xw sp := by omega
    simp only [hc, ite_true]
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  · have hnn : (⟨xw sp, sp.f - (src.expo' sp - sp.bias)⟩ : BV).isNeg = false := by
      unfold BV.isNeg; simp only [decide_eq_false_iff_not]; omega
    simp only [hc, ite_false, hnn]
    simp

end FloatBv
