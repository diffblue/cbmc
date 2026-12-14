/-
Module: `is_equal` and `relation` of `float_bvt`

`relation(x, rel, y)` is IEEE comparison of the values `dec sp x`, `dec sp y`
(`relSpec`, the same statement as `relation_enc` of `../floatbv`), and
`is_equal` is IEEE equality.  The proof reuses `decode_cmp` and
`rel_formula` of `../floatbv`: the C++ compares the patterns as unsigned
numbers ("this works due to the BIAS"), `scaledMag_lt_iff` there.
-/

import FloatBv.Proof.Classify
import Floatbv.Proof.Relation

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

theorem bv_eq_iff (x y : BV) (h : x.w = y.w) : (x = y) ↔ x.v = y.v := by
  cases x; cases y; simp_all

theorem bne_eq_xor (a b : Bool) : (a != b) = xor a b := by cases a <;> cases b <;> rfl

theorem isZero_eq (a : BV) (h : a.w = sp.width) :
    isZero a = decide (a.v % 2 ^ (sp.f + sp.e) = 0) := by
  unfold isZero
  rw [band_mask sp a h]
  exact Bool.eq_iff_iff.mpr (by simp [BV.mk.injEq])

theorem value_split (a : BV) (h : a.w = sp.width) (wf : a.Wf) :
    a.v = a.v % 2 ^ (sp.f + sp.e) + 2 ^ (sp.f + sp.e) * (a.sgn sp).toNat := by
  unfold BV.Wf at wf
  rw [h] at wf
  have hp := Nat.two_pow_pos (sp.f + sp.e)
  have h2 : 2 ^ sp.width = 2 * 2 ^ (sp.f + sp.e) := by
    rw [width_eq, Nat.pow_succ']
  have hd : a.v / 2 ^ (sp.f + sp.e) < 2 := by
    rw [Nat.div_lt_iff_lt_mul hp]; omega
  have hm := Nat.mod_add_div a.v (2 ^ (sp.f + sp.e))
  unfold BV.sgn
  have : a.v / 2 ^ (sp.f + sp.e) % 2 = a.v / 2 ^ (sp.f + sp.e) := Nat.mod_eq_of_lt hd
  rw [this]
  rcases (by omega : a.v / 2 ^ (sp.f + sp.e) = 0 ∨ a.v / 2 ^ (sp.f + sp.e) = 1) with h0 | h0
  · rw [h0] at hm ⊢; simp only [Nat.mul_zero, Nat.add_zero] at hm ⊢
    simp; omega
  · rw [h0] at hm ⊢; simp only [Nat.mul_one] at hm ⊢
    simp; omega

/-- The comparison, in terms of magnitudes and signs of the fields. -/
theorem cmp_key (x y : BV) (hx : x.w = sp.width) (hy : y.w = sp.width) (wx : x.Wf) (wy : y.Wf)
    (hn1 : (dec sp x).isNaN = false) (hn2 : (dec sp y).isNaN = false) :
    let W := 2 ^ (sp.f + sp.e)
    let s1 := x.sgn sp
    let s2 := y.sgn sp
    let lt3 := if xor s1 s2 = true then s1 else xor (decide (x.v < y.v)) (s1 && s2)
    let be := decide (x.v = y.v)
    let bz := decide (x.v % W = 0) && decide (y.v % W = 0)
    FVal.flt (dec sp x) (dec sp y) = (lt3 && !be && !bz) ∧
    FVal.feq (dec sp x) (dec sp y) = (be || bz) ∧
    FVal.fle (dec sp x) (dec sp y) = (lt3 || bz || be) := by
  intro W s1 s2 lt3 be bz
  have fx1 : fracField sp x.bits = x.frac sp := by
    unfold BV.bits; rw [hx, fracField_natBits]; rfl
  have fx2 : expField sp x.bits = x.expo sp := by
    unfold BV.bits; rw [hx, expField_natBits]; rfl
  have fx3 : signField x.bits = x.sgn sp := by
    unfold BV.bits; rw [hx, signField_natBits]; rfl
  have fy1 : fracField sp y.bits = y.frac sp := by
    unfold BV.bits; rw [hy, fracField_natBits]; rfl
  have fy2 : expField sp y.bits = y.expo sp := by
    unfold BV.bits; rw [hy, expField_natBits]; rfl
  have fy3 : signField y.bits = y.sgn sp := by
    unfold BV.bits; rw [hy, signField_natBits]; rfl
  have hF1 : x.frac sp < 2 ^ sp.f := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hF2 : y.frac sp < 2 ^ sp.f := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hE1 : x.expo sp < 2 ^ sp.e := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hE2 : y.expo sp < 2 ^ sp.e := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨c1, c2⟩ := decode_cmp sp x.bits y.bits (by rw [fx1]; exact hF1) (by rw [fy1]; exact hF2)
    (by rw [fx2]; exact hE1) (by rw [fy2]; exact hE2) hn1 hn2
  simp only [patKey, patMag, fx1, fx2, fx3, fy1, fy2, fy3] at c1 c2
  have sx := split_fields sp x
  have sy := split_fields sp y
  have hK1 : x.v % W < W := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hK2 : y.v % W < W := Nat.mod_lt _ (Nat.two_pow_pos _)
  have f := rel_formula W s1 s2 (x.v % W) (y.v % W)
    (scaledMag sp.f (x.expo sp) (x.frac sp)) (scaledMag sp.f (y.expo sp) (y.frac sp)) hK1 hK2
    (by rw [sx, sy]; exact scaledMag_lt_iff hF1 hF2)
    (by rw [sx, sy]; exact scaledMag_lt_iff hF2 hF1)
    (by rw [sx, sy]; exact scaledMag_eq_iff hF1 hF2)
    (by rw [sx, scaledMag_eq_zero, key_zero])
    (by rw [sy, scaledMag_eq_zero, key_zero])
  obtain ⟨f1, f2, f3⟩ := f
  have vx := value_split sp x hx wx
  have vy := value_split sp y hy wy
  have e1 : x.v % W + W * s1.toNat = x.v := vx.symm
  have e2 : y.v % W + W * s2.toNat = y.v := vy.symm
  simp only [e1, e2] at f1 f2 f3
  refine ⟨?_, ?_, ?_⟩
  · unfold dec; rw [c1]; exact f1
  · unfold dec; rw [c2]; exact f2
  · unfold FVal.fle; unfold dec; rw [c1, c2]; exact f3

theorem relationBase_spec (x y : BV) (hx : x.w = sp.width) (hy : y.w = sp.width) (wx : x.Wf)
    (wy : y.Wf) (r : Relt) (hr : r = .lt ∨ r = .le ∨ r = .eq) :
    relationBase sp x r y = relSpec r (dec sp x) (dec sp y) := by
  have hxy : x.w = y.w := by rw [hx, hy]
  have hbe : decide (x = y) = decide (x.v = y.v) :=
    Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact bv_eq_iff x y hxy)
  have hs1 := signBit_eq sp x hx
  have hs2 := signBit_eq sp y hy
  have hz1 := isZero_eq sp x hx
  have hz2 := isZero_eq sp y hy
  have hn1 := isnan_spec sp x hx
  have hn2 := isnan_spec sp y hy
  have hult : x.ult y = decide (x.v < y.v) := rfl
  unfold relationBase
  simp only [hbe, hs1, hs2, hz1, hz2, hn1, hn2, hult, bne_eq_xor]
  cases hn : ((dec sp x).isNaN || (dec sp y).isNaN)
  · simp only [Bool.or_eq_false_iff] at hn
    obtain ⟨k1, k2, k3⟩ := cmp_key sp x y hx hy wx wy hn.1 hn.2
    rcases hr with rfl | rfl | rfl
    · simp only [relSpec, k1, Bool.not_false, Bool.and_true]
    · simp only [relSpec, k3, Bool.not_false, Bool.and_true, Bool.or_assoc]
    · simp only [relSpec, k2, Bool.not_false, Bool.and_true]
  · have hnn := nan_cmp hn
    rcases hr with rfl | rfl | rfl
    · simp [relSpec, hnn.1]
    · simp [relSpec, hnn.2.2]
    · simp [relSpec, hnn.2.1]

/-- `relation(src1, rel, src2)` is IEEE comparison of the values: NaN is
unordered, `+0 = -0`, and `-inf < finite < +inf`. -/
theorem relation_spec (x y : BV) (hx : x.w = sp.width) (hy : y.w = sp.width) (wx : x.Wf)
    (wy : y.Wf) (r : Relt) : relation sp x r y = relSpec r (dec sp x) (dec sp y) := by
  cases r with
  | lt => exact relationBase_spec sp x y hx hy wx wy .lt (Or.inl rfl)
  | le => exact relationBase_spec sp x y hx hy wx wy .le (Or.inr (Or.inl rfl))
  | eq => exact relationBase_spec sp x y hx hy wx wy .eq (Or.inr (Or.inr rfl))
  | gt => exact relationBase_spec sp y x hy hx wy wx .lt (Or.inl rfl)
  | ge => exact relationBase_spec sp y x hy hx wy wx .le (Or.inr (Or.inl rfl))

/-- `is_equal` is IEEE equality. -/
theorem isEqual_spec (x y : BV) (hx : x.w = sp.width) (hy : y.w = sp.width) (wx : x.Wf)
    (wy : y.Wf) : isEqual sp x y = FVal.feq (dec sp x) (dec sp y) := by
  have := relation_spec sp x y hx hy wx wy .eq
  simp only [relSpec] at this
  rw [← this]
  unfold isEqual relation relationBase
  rfl

end FloatBv
