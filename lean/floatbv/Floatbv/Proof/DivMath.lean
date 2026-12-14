/-
Module: The arithmetic behind `div`

Rounding the rational quotient `N / D * 2^X` (`Spec/Div.lean`) and the
lemma that makes the circuit correct: the quotient `q = A / B` of two
naturals with `2^(f+1) <= q`, with a sticky bit `st` for a non-zero
remainder (`M = 2 q + st`), rounds to the same value as the exact quotient
(`div_roundMag`).  No circuits here.
-/

import Floatbv.Spec.Div
import Floatbv.Proof.RoundFinal
import Floatbv.Proof.MulMath

namespace Floatbv

open Flattening

theorem roundUpQ_scale (rm : RM) (neg : Bool) (m0 r den c : Nat) (hc : 0 < c) :
    roundUpQ rm neg m0 (r * c) (den * c) = roundUpQ rm neg m0 r den := by
  have h1 : den * c < 2 * (r * c) ↔ den < 2 * r := by
    rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_right hc
  have h2 : 2 * (r * c) = den * c ↔ 2 * r = den := by
    rw [← Nat.mul_assoc]; exact Nat.mul_right_cancel_iff hc
  have h3 : den * c ≤ 2 * (r * c) ↔ den ≤ 2 * r := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right_iff hc
  have h4 : 0 < r * c ↔ 0 < r := by
    constructor
    · intro h; exact Nat.pos_of_ne_zero (fun h0 => by simp [h0] at h)
    · intro h; exact Nat.mul_pos h hc
  cases rm <;> simp only [roundUpQ, h1, h2, h3, h4]

theorem roundMagFin_scale (sp : FSpec) (rm : RM) (neg : Bool) (num den c : Nat) (q : Int)
    (hc : 0 < c) :
    roundMagFin sp rm neg (num * c) (den * c) q = roundMagFin sp rm neg num den q := by
  unfold roundMagFin
  simp only []
  rw [Nat.mul_div_mul_right _ _ hc, Nat.mul_mod_mul_right, roundUpQ_scale _ _ _ _ _ _ hc]

theorem roundMagQ0_cancel (sp : FSpec) (rm : RM) (neg : Bool) (N D c : Nat) (X : Int)
    (hc : 0 < c) : roundMagQ0 sp rm neg (N * c) (D * c) X = roundMagQ0 sp rm neg N D X := by
  unfold roundMagQ0
  simp only []
  rw [Nat.mul_div_mul_right _ _ hc]
  generalize max sp.qmin (X + ((Nat.log2 (N / D) : Nat) : Int) - (sp.f : Int)) = q
  generalize (X - q).toNat = a
  generalize (-(X - q)).toNat = b
  rw [show N * c * 2 ^ a = N * 2 ^ a * c by ac_rfl, show D * c * 2 ^ b = D * 2 ^ b * c by ac_rfl]
  exact roundMagFin_scale sp rm neg _ _ c q hc

theorem log2_div_scale (N D k : Nat) (hD : 0 < D) (hDN : D ≤ N) :
    Nat.log2 (N * 2 ^ k / D) = Nat.log2 (N / D) + k := by
  have hND : N / D ≠ 0 := by
    have := (Nat.le_div_iff_mul_le hD).mpr (by omega : 1 * D ≤ N); omega
  have h1 : 2 ^ Nat.log2 (N / D) ≤ N / D := Nat.log2_self_le hND
  have h2 : N / D < 2 ^ (Nat.log2 (N / D) + 1) := Nat.lt_log2_self
  have h1' : 2 ^ Nat.log2 (N / D) * D ≤ N := (Nat.le_div_iff_mul_le hD).mp h1
  have h2' : N < 2 ^ (Nat.log2 (N / D) + 1) * D := (Nat.div_lt_iff_lt_mul hD).mp h2
  generalize Nat.log2 (N / D) = L at *
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have hlow : 2 ^ (L + k) ≤ N * 2 ^ k / D := by
    rw [Nat.le_div_iff_mul_le hD, Nat.pow_add]
    calc 2 ^ L * 2 ^ k * D = (2 ^ L * D) * 2 ^ k := by ac_rfl
      _ ≤ N * 2 ^ k := Nat.mul_le_mul_right _ h1'
  have hne : N * 2 ^ k / D ≠ 0 := by
    have := Nat.two_pow_pos (L + k); omega
  rw [Nat.log2_eq_iff hne]
  refine ⟨hlow, ?_⟩
  rw [Nat.div_lt_iff_lt_mul hD, show L + k + 1 = (L + 1) + k by omega, Nat.pow_add]
  calc N * 2 ^ k < (2 ^ (L + 1) * D) * 2 ^ k := Nat.mul_lt_mul_of_pos_right h2' hp
    _ = 2 ^ (L + 1) * 2 ^ k * D := by ac_rfl

theorem roundMagQ0_scaleN (sp : FSpec) (rm : RM) (neg : Bool) (N D k : Nat) (X : Int)
    (hD : 0 < D) (hDN : D ≤ N) :
    roundMagQ0 sp rm neg (N * 2 ^ k) D (X - k) = roundMagQ0 sp rm neg N D X := by
  unfold roundMagQ0
  simp only []
  rw [log2_div_scale N D k hD hDN]
  rw [show (X - (k : Int)) + ((Nat.log2 (N / D) + k : Nat) : Int) - (sp.f : Int) =
    X + ((Nat.log2 (N / D) : Nat) : Int) - (sp.f : Int) by push_cast; omega]
  generalize max sp.qmin (X + ((Nat.log2 (N / D) : Nat) : Int) - (sp.f : Int)) = q
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  by_cases hA : (k : Int) ≤ X - q
  · obtain ⟨a1, ha1⟩ : ∃ a, (X - k - q).toNat = a := ⟨_, rfl⟩
    obtain ⟨a2, ha2⟩ : ∃ a, (X - q).toNat = a := ⟨_, rfl⟩
    have e1 : (-(X - k - q)).toNat = 0 := by omega
    have e2 : (-(X - q)).toNat = 0 := by omega
    rw [ha1, ha2, e1, e2, Nat.mul_assoc, ← Nat.pow_add, show k + a1 = a2 by omega]
  · by_cases hB : 0 ≤ X - q
    · obtain ⟨a2, ha2⟩ : ∃ a, (X - q).toNat = a := ⟨_, rfl⟩
      obtain ⟨b1, hb1⟩ : ∃ a, (-(X - k - q)).toNat = a := ⟨_, rfl⟩
      have e1 : (X - k - q).toNat = 0 := by omega
      have e2 : (-(X - q)).toNat = 0 := by omega
      have hb : b1 + a2 = k := by omega
      have hc : 0 < 2 ^ b1 := Nat.two_pow_pos b1
      rw [e1, ha2, hb1, e2]
      have := roundMagFin_scale sp rm neg (N * 2 ^ a2) (D * 2 ^ 0) (2 ^ b1) q hc
      rw [← this]
      congr 1
      · simp only [Nat.pow_zero, Nat.mul_one]
        rw [Nat.mul_assoc, ← Nat.pow_add, show a2 + b1 = k by omega]
      · rw [Nat.pow_zero, Nat.mul_one]
    · obtain ⟨b2, hb2⟩ : ∃ a, (-(X - q)).toNat = a := ⟨_, rfl⟩
      obtain ⟨b1, hb1⟩ : ∃ a, (-(X - k - q)).toNat = a := ⟨_, rfl⟩
      have e1 : (X - k - q).toNat = 0 := by omega
      have e2 : (X - q).toNat = 0 := by omega
      have hb : b1 = b2 + k := by omega
      rw [e1, e2, hb1, hb2, hb]
      have := roundMagFin_scale sp rm neg (N * 2 ^ 0) (D * 2 ^ b2) (2 ^ k) q hk
      rw [← this]
      congr 1
      · rw [Nat.pow_zero, Nat.mul_one, Nat.mul_one]
      · rw [Nat.mul_assoc, ← Nat.pow_add]

/-- Equal rationals round equally: `N / D * 2^X = N' / D' * 2^X'` as an
`ExEq` of the cross products. -/
theorem roundMagQ0_eq (sp : FSpec) (rm : RM) (neg : Bool) (N D N' D' : Nat) (X X' : Int)
    (hD : 0 < D) (hD' : 0 < D') (hDN : D ≤ N) (hDN' : D' ≤ N')
    (h : ExEq (N * D') X (N' * D) X') :
    roundMagQ0 sp rm neg N D X = roundMagQ0 sp rm neg N' D' X' := by
  obtain ⟨m, a, b, hx, hy, hm⟩ := h
  have hDD : 0 < D * D' := Nat.mul_pos hD hD'
  have l1 : roundMagQ0 sp rm neg N D X = roundMagQ0 sp rm neg (N * D') (D * D') X :=
    (roundMagQ0_cancel sp rm neg N D D' X hD').symm
  have l2 : roundMagQ0 sp rm neg N' D' X' = roundMagQ0 sp rm neg (N' * D) (D' * D) X' :=
    (roundMagQ0_cancel sp rm neg N' D' D X' hD).symm
  have r1 := roundMagQ0_scaleN sp rm neg (N * D') (D * D') a X hDD
    (Nat.mul_le_mul_right _ hDN)
  have r2 := roundMagQ0_scaleN sp rm neg (N' * D) (D' * D) b X' (by rw [Nat.mul_comm]; exact hDD)
    (Nat.mul_le_mul_right _ hDN')
  rw [l1, l2, ← r1, ← r2, show X - (a : Int) = m by omega, show X' - (b : Int) = m by omega,
    hm, Nat.mul_comm D' D]

theorem log2_two_mul_add (q st : Nat) (hq : 1 ≤ q) (hst : st < 2) :
    Nat.log2 (2 * q + st) = Nat.log2 q + 1 := by
  have h1 : 2 ^ Nat.log2 q ≤ q := Nat.log2_self_le (by omega)
  have h2 : q < 2 ^ (Nat.log2 q + 1) := Nat.lt_log2_self
  generalize Nat.log2 q = L at *
  have : 2 * q + st ≠ 0 := by omega
  rw [Nat.log2_eq_iff this]
  have e1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ]; omega
  have e2 : 2 ^ (L + 1 + 1) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ]; omega
  omega

theorem mod_of_decomp (x y z n : Nat) (h : x = y * n + z) (hz : z < n) : x % n = z := by
  rw [h, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz]

/-- The remainder of `2 q + st` by `2 c`. -/
theorem mod_two_mul_add (q st c : Nat) (hc : 0 < c) (hst : st < 2) :
    (2 * q + st) % (2 * c) = 2 * (q % c) + st := by
  have h1 := Nat.div_add_mod q c
  have h2 := Nat.mod_lt q hc
  generalize q / c = u at *
  generalize q % c = a at *
  apply mod_of_decomp _ u
  · have : u * (2 * c) = 2 * (c * u) := by ac_rfl
    omega
  · omega

/-- The remainder of `A = B q + r` by `B c`. -/
theorem mod_mul_decomp (B q r c : Nat) (hr : r < B) (hc : 0 < c) :
    (B * q + r) % (B * c) = B * (q % c) + r := by
  have h1 := Nat.div_add_mod q c
  have h2 := Nat.mod_lt q hc
  have h3 : B * (q % c + 1) ≤ B * c := Nat.mul_le_mul_left B h2
  rw [Nat.mul_succ] at h3
  generalize q / c = u at *
  generalize q % c = a at *
  apply mod_of_decomp _ u
  · have : B * q = u * (B * c) + B * a := by
      have e : B * (c * u) = u * (B * c) := by ac_rfl
      rw [← h1, Nat.mul_add, e]
    rw [this, Nat.add_assoc]
  · omega

theorem div_cmp (B a h r st : Nat) (hB : 0 < B) (hr : r < B) (ha : a < 2 * h)
    (hst : (r = 0 ∧ st = 0) ∨ (0 < r ∧ st = 1)) :
    (2 * h < 2 * a + st ↔ B * (2 * h) < 2 * (B * a + r)) ∧
    (2 * a + st = 2 * h ↔ 2 * (B * a + r) = B * (2 * h)) ∧
    (2 * h ≤ 2 * a + st ↔ B * (2 * h) ≤ 2 * (B * a + r)) ∧
    (0 < 2 * a + st ↔ 0 < B * a + r) := by
  have hBh : B * (2 * h) = 2 * (B * h) := by rw [Nat.mul_left_comm]
  have h0 : (a = 0 ∧ B * a = 0) ∨ (0 < a ∧ 0 < B * a) := by
    rcases Nat.eq_zero_or_pos a with h | h
    · left; subst h; simp
    · right; exact ⟨h, Nat.mul_pos hB h⟩
  rw [hBh]
  rcases Nat.lt_trichotomy a h with hlt | heq | hgt
  · have h3 := Nat.mul_le_mul_left B (show a + 1 ≤ h by omega)
    rw [Nat.mul_succ] at h3
    generalize B * a = Ba at *
    generalize B * h = Bh at *
    omega
  · subst heq
    generalize B * a = Ba at *
    omega
  · have h3 := Nat.mul_le_mul_left B (show h + 1 ≤ a by omega)
    rw [Nat.mul_succ] at h3
    generalize B * a = Ba at *
    generalize B * h = Bh at *
    omega

/-- The rounding decision for `M = 2 q + st` with the dropped bits `2 a + st`
of `2^(e+1)` is the decision for the exact quotient `A / B`. -/
theorem div_decision (rm : RM) (neg : Bool) (A B e st : Nat) (hB : 0 < B) (he : 1 ≤ e)
    (hst : (A % B = 0 ∧ st = 0) ∨ (0 < A % B ∧ st = 1)) :
    roundUp rm neg (A / B / 2 ^ e) ((2 * (A / B) + st) % 2 ^ (e + 1)) (e + 1) =
      roundUpQ rm neg (A / B / 2 ^ e) (A % (B * 2 ^ e)) (B * 2 ^ e) := by
  have hr := Nat.mod_lt A hB
  have hA := Nat.div_add_mod A B
  obtain ⟨h, hh⟩ : ∃ h, 2 ^ e = 2 * h := ⟨2 ^ (e - 1), by
    rw [← Nat.pow_succ']; congr 1; omega⟩
  have hc : 0 < 2 ^ e := Nat.two_pow_pos e
  have e1 : (2 * (A / B) + st) % 2 ^ (e + 1) = 2 * (A / B % 2 ^ e) + st := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2]
    exact mod_two_mul_add _ _ _ hc (by omega)
  have e2 : A % (B * 2 ^ e) = B * (A / B % 2 ^ e) + A % B := by
    conv => lhs; rw [← hA]
    exact mod_mul_decomp B (A / B) (A % B) (2 ^ e) hr hc
  have ha : A / B % 2 ^ e < 2 * h := by rw [← hh]; exact Nat.mod_lt _ hc
  have hcmp := div_cmp B (A / B % 2 ^ e) h (A % B) st hB hr ha hst
  rw [e1, e2]
  generalize A / B % 2 ^ e = a at *
  generalize A / B / 2 ^ e = m0
  have hpow : 2 ^ (e + 1 - 1) = 2 * h := by rw [Nat.add_sub_cancel]; exact hh
  rw [hh]
  obtain ⟨c1, c2, c3, c4⟩ := hcmp
  cases rm <;> simp only [roundUp, roundUpQ, hpow, decide_eq_decide.mpr c1,
    decide_eq_decide.mpr c2, decide_eq_decide.mpr c3, decide_eq_decide.mpr c4]

/-- The quotient `A / B` with a sticky bit for the remainder rounds like the
exact quotient: `M = 2 (A / B) + st`, `st = 1` iff `A % B ≠ 0`, written with
the exponent one lower.  Needs `2^(f+1) ≤ A / B`, i.e. `M` has at least the
`f + 1` significant bits, a guard bit and the sticky bit. -/
theorem div_roundMag (sp : FSpec) (rm : RM) (neg : Bool) (A B : Nat) (X : Int)
    (hB : 0 < B) (hq : 2 ^ (sp.f + 1) ≤ A / B) :
    roundMag sp rm neg (2 * (A / B) + (if A % B = 0 then 0 else 1)) (X - 1) =
      roundMagQ0 sp rm neg A B X := by
  obtain ⟨st, hst⟩ : ∃ st, st = (if A % B = 0 then 0 else 1) := ⟨_, rfl⟩
  rw [← hst]
  have hstc : (A % B = 0 ∧ st = 0) ∨ (0 < A % B ∧ st = 1) := by
    by_cases h : A % B = 0
    · left; rw [ite_pos' h] at hst; exact ⟨h, hst⟩
    · right; rw [ite_neg' h] at hst; exact ⟨Nat.pos_of_ne_zero h, hst⟩
  have hq1 : 1 ≤ A / B := by have := Nat.two_pow_pos (sp.f + 1); omega
  have hlogM := log2_two_mul_add (A / B) st hq1 (by omega)
  have hL : sp.f + 1 ≤ Nat.log2 (A / B) := (Nat.le_log2 (by omega)).mpr hq
  unfold roundMag roundMagQ0 roundMagFin
  simp only []
  rw [ite_neg' (show ¬ (2 * (A / B) + st = 0) by omega), hlogM]
  have hQ : max sp.qmin (X - 1 + ((Nat.log2 (A / B) + 1 + 1 : Nat) : Int) -
      ((sp.f + 1 : Nat) : Int)) = max sp.qmin (X + ((Nat.log2 (A / B) : Nat) : Int) - (sp.f : Int)) := by
    push_cast; omega
  rw [hQ]
  generalize hQ' : max sp.qmin (X + ((Nat.log2 (A / B) : Nat) : Int) - (sp.f : Int)) = Q
  have hQ1 : X + 1 ≤ Q := by omega
  rw [ite_neg' (show ¬ (Q ≤ X - 1) by omega)]
  obtain ⟨e, he⟩ : ∃ e, (-(X - Q)).toNat = e := ⟨_, rfl⟩
  have e0 : (X - Q).toNat = 0 := by omega
  have e1 : (Q - (X - 1)).toNat = e + 1 := by omega
  have he1 : 1 ≤ e := by omega
  rw [e0, he, e1]
  have hdiv : (2 * (A / B) + st) / 2 ^ (e + 1) = A / B / 2 ^ e := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, ← Nat.div_div_eq_div_mul]
    congr 1; omega
  have hdiv2 : A * 2 ^ 0 / (B * 2 ^ e) = A / B / 2 ^ e := by
    rw [Nat.pow_zero, Nat.mul_one, Nat.div_div_eq_div_mul]
  rw [hdiv, hdiv2, Nat.pow_zero, Nat.mul_one, div_decision rm neg A B e st hB he1 hstc]

theorem ExEq.ne_zero {M M' : Nat} {X X' : Int} (h : ExEq M X M' X') (hM : M' ≠ 0) : M ≠ 0 := by
  obtain ⟨m, a, b, _, _, hm⟩ := h
  intro h0
  rw [h0, Nat.zero_mul] at hm
  have := Nat.two_pow_pos b
  have : M' * 2 ^ b ≠ 0 := Nat.mul_ne_zero hM (by omega)
  omega

/-- The value of a quotient of unpacked operands: the dividend `F1 * 2^δ`
(`F1` of value `N1`), `F2` of value `N2`, the quotient `A / B` of
`A = F1 * 2^δ * 2^(f+2)` by `B = F2` with a sticky bit, and the exponent
`E1 - δ - E2 - f - 3` round to the rounding of the exact quotient `N1 / N2`. -/
theorem div_value_fin (sp : FSpec) (rm : RM) (neg : Bool) (N1 N2 F1 F2 δ M : Nat)
    (E1 E2 Y : Int) (hN1 : N1 ≠ 0) (hN2 : N2 ≠ 0)
    (h1 : ExEq F1 (E1 - sp.f) N1 sp.qmin) (h2 : ExEq F2 (E2 - sp.f) N2 sp.qmin)
    (htop : 2 ^ sp.f ≤ F1 * 2 ^ δ) (hF2 : F2 < 2 ^ (sp.f + 1))
    (hM : M = 2 * (F1 * 2 ^ δ * 2 ^ (sp.f + 2) / F2) +
      (if F1 * 2 ^ δ * 2 ^ (sp.f + 2) % F2 = 0 then 0 else 1))
    (hY : Y = E1 - δ - E2 - sp.f - 3) :
    roundValCpp sp rm (XVal.fin neg M Y) = roundValQ sp rm neg N1 N2 0 := by
  have hF2ne : F2 ≠ 0 := h2.ne_zero hN2
  have hB : 0 < F2 := Nat.pos_of_ne_zero hF2ne
  have hAq : 2 ^ (sp.f + 1) ≤ F1 * 2 ^ δ * 2 ^ (sp.f + 2) / F2 := by
    rw [Nat.le_div_iff_mul_le hB]
    calc 2 ^ (sp.f + 1) * F2 ≤ 2 ^ (sp.f + 1) * 2 ^ (sp.f + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ sp.f * 2 ^ (sp.f + 2) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      _ ≤ F1 * 2 ^ δ * 2 ^ (sp.f + 2) := Nat.mul_le_mul_right _ htop
  have hBA : F2 ≤ F1 * 2 ^ δ * 2 ^ (sp.f + 2) := by
    have h1 : 1 ≤ F1 * 2 ^ δ * 2 ^ (sp.f + 2) / F2 := by
      have := Nat.two_pow_pos (sp.f + 1); omega
    have := (Nat.le_div_iff_mul_le hB).mp h1
    omega
  obtain ⟨m1, a1, b1, hx1, hy1, hm1⟩ := h1
  obtain ⟨m2, a2, b2, hx2, hy2, hm2⟩ := h2
  have hY' : Y = (E1 - δ - E2 - sp.f - 2) - 1 := by omega
  have hmag := div_roundMag sp rm neg (F1 * 2 ^ δ * 2 ^ (sp.f + 2)) F2 (E1 - δ - E2 - sp.f - 2)
    hB hAq
  rw [← hM] at hmag
  have hk : N2 < 2 ^ (Nat.log2 N2 + 1) := Nat.lt_log2_self
  have hkN : N2 ≤ N1 * 2 ^ (Nat.log2 N2 + 1) := by
    have : 1 ≤ N1 := Nat.pos_of_ne_zero hN1
    calc N2 ≤ 2 ^ (Nat.log2 N2 + 1) := by omega
      _ = 1 * 2 ^ (Nat.log2 N2 + 1) := by rw [Nat.one_mul]
      _ ≤ N1 * 2 ^ (Nat.log2 N2 + 1) := Nat.mul_le_mul_right _ this
  have hQ : roundMagQ0 sp rm neg (F1 * 2 ^ δ * 2 ^ (sp.f + 2)) F2 (E1 - δ - E2 - sp.f - 2) =
      roundMagQ sp rm neg N1 N2 0 := by
    unfold roundMagQ
    rw [ite_neg' hN1]
    apply roundMagQ0_eq _ _ _ _ _ _ _ _ _ hB (Nat.pos_of_ne_zero hN2) hBA hkN
    generalize Nat.log2 N2 + 1 = k at *
    -- key: F1 * N2 * 2^(a1 + b2) = N1 * F2 * 2^(b1 + a2)
    have key : F1 * N2 * 2 ^ (a1 + b2) = N1 * F2 * 2 ^ (b1 + a2) := by
      calc F1 * N2 * 2 ^ (a1 + b2) = (F1 * 2 ^ a1) * (N2 * 2 ^ b2) := by
            rw [Nat.pow_add]; ac_rfl
        _ = (N1 * 2 ^ b1) * (F2 * 2 ^ a2) := by rw [hm1, hm2.symm]
        _ = N1 * F2 * 2 ^ (b1 + a2) := by rw [Nat.pow_add]; ac_rfl
    refine ⟨-(k : Int) - ((b1 + a2 + δ + sp.f + 2 : Nat) : Int), a1 + b2 + k,
      b1 + a2 + δ + sp.f + 2, by omega, by omega, ?_⟩
    calc F1 * 2 ^ δ * 2 ^ (sp.f + 2) * N2 * 2 ^ (a1 + b2 + k)
        = (F1 * N2 * 2 ^ (a1 + b2)) * (2 ^ δ * 2 ^ (sp.f + 2) * 2 ^ k) := by
          rw [Nat.pow_add 2 (a1 + b2) k]; ac_rfl
      _ = (N1 * F2 * 2 ^ (b1 + a2)) * (2 ^ δ * 2 ^ (sp.f + 2) * 2 ^ k) := by rw [key]
      _ = N1 * 2 ^ k * F2 * 2 ^ (b1 + a2 + δ + sp.f + 2) := by
          rw [show b1 + a2 + δ + sp.f + 2 = (b1 + a2 + δ) + (sp.f + 2) by omega, Nat.pow_add 2 _ (sp.f + 2),
            Nat.pow_add 2 (b1 + a2) δ]; ac_rfl
  rw [roundValCpp_fin, hY', hmag, hQ]
  rfl

theorem roundUpQ_pow (rm : RM) (neg : Bool) (m0 r d : Nat) (hd : 1 ≤ d) :
    roundUpQ rm neg m0 r (2 ^ d) = roundUp rm neg m0 r d := by
  have h : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have h2 : 2 * r = 2 ^ d ↔ r = 2 ^ (d - 1) := by omega
  have h3 : 2 ^ d < 2 * r ↔ 2 ^ (d - 1) < r := by omega
  have h4 : 2 ^ d ≤ 2 * r ↔ 2 ^ (d - 1) ≤ r := by omega
  cases rm <;> simp only [roundUpQ, roundUp, h2, h3, h4, gt_iff_lt, ge_iff_le]

/-- Sanity check of the rational rounding: for the quotient by one it is
`roundMag`. -/
theorem roundMagQ0_one (sp : FSpec) (rm : RM) (neg : Bool) (N : Nat) (X : Int) (hN : N ≠ 0) :
    roundMagQ0 sp rm neg N 1 X = roundMag sp rm neg N X := by
  unfold roundMagQ0 roundMag roundMagFin
  simp only []
  rw [ite_neg' hN, Nat.div_one]
  have hq : max sp.qmin (X + ((Nat.log2 N : Nat) : Int) - (sp.f : Int)) =
      max sp.qmin (X + ((Nat.log2 N + 1 : Nat) : Int) - ((sp.f + 1 : Nat) : Int)) := by
    push_cast; omega
  rw [hq]
  generalize hQ' : max sp.qmin (X + ((Nat.log2 N + 1 : Nat) : Int) - ((sp.f + 1 : Nat) : Int)) = Q
  have hQ1 : sp.qmin ≤ Q := by omega
  by_cases h : Q ≤ X
  · rw [ite_pos' h]
    have e1 : (-(X - Q)).toNat = 0 := by omega
    rw [e1, Nat.pow_zero, Nat.one_mul, Nat.div_one, Nat.mod_one]
    have : roundUpQ rm neg (N * 2 ^ (X - Q).toNat) 0 1 = false := by
      cases rm <;> simp [roundUpQ]
    rw [this]
    simp only [Bool.toNat_false, Nat.add_zero]
    rw [Nat.mul_assoc, pow_toNat_add _ _ (by omega)]
    congr 2; omega
  · rw [ite_neg' h]
    have e1 : (X - Q).toNat = 0 := by omega
    obtain ⟨d, hd⟩ : ∃ d, (Q - X).toNat = d := ⟨_, rfl⟩
    have e2 : (-(X - Q)).toNat = d := by omega
    have hd1 : 1 ≤ d := by omega
    rw [e1, e2, hd, Nat.pow_zero, Nat.mul_one, Nat.one_mul, roundUpQ_pow rm neg _ _ d hd1]

/-- `roundMagQ` agrees with `roundMagQ0` where the latter is defined: the
choice of the scale `k` in `roundMagQ` does not matter. -/
theorem roundMagQ_of_le (sp : FSpec) (rm : RM) (neg : Bool) (N D : Nat) (X : Int)
    (hD : 0 < D) (hDN : D ≤ N) :
    roundMagQ sp rm neg N D X = roundMagQ0 sp rm neg N D X := by
  unfold roundMagQ
  rw [ite_neg' (show N ≠ 0 by omega)]
  exact roundMagQ0_scaleN sp rm neg N D _ X hD hDN

end Floatbv
