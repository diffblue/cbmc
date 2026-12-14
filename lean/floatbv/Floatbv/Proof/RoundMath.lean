/-
Module: The arithmetic of rounding

Facts about `roundUp`, `roundMag` and `roundVal` (`Spec/Round.lean`) on
natural numbers; no circuits.  The circuits of `Impl/Rounder.lean` are
related to these in `Proof/Rounder.lean`.

* `roundUp_eq`: the rounding decision depends on the lowest kept bit, the
  guard bit and the sticky bit only (`rup`).
* `roundMag_scale`: `roundMag` does not change when the exact value is
  written with more bits, `M * 2^k * 2^(X - k)`.
* `roundMag_normal`, `roundMag_subnormal`: `roundMag` of a normalised
  significand with `n` bits is the rounding the circuit performs (drop the
  low bits, round, and in the subnormal case shift first).
* `roundValCpp_eq_roundVal`: the C++ rounds like IEEE 754 except for
  overflow under round-ties-to-away (finding G1).
-/

import Floatbv.Spec.Round

namespace Floatbv

open Flattening

/-- Turn a goal `decide p = (… && …)` into arithmetic. -/
macro "boolOmega" : tactic =>
  `(tactic| (apply Bool.eq_iff_iff.mpr
             simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
               Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq, Bool.not_eq_true]
             omega))

/-! ## The rounding decision -/

/-- The rounding decision from the lowest kept bit, the guard (rounding)
bit and the sticky bit: `fraction_rounding_decision`. -/
def rup (rm : RM) (neg : Bool) (lsb g s : Bool) : Bool :=
  match rm with
  | .even => g && (lsb || s)
  | .away => g
  | .zero => false
  | .plusInf => !neg && (g || s)
  | .minusInf => neg && (g || s)

theorem roundUp_eq (rm : RM) (neg : Bool) (m0 r d : Nat) (hd : 1 ≤ d) (hr : r < 2 ^ d) :
    roundUp rm neg m0 r d =
      rup rm neg (m0 % 2 == 1) (decide (2 ^ (d - 1) ≤ r)) (decide (r % 2 ^ (d - 1) ≠ 0)) := by
  have hh : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hpos : 0 < 2 ^ (d - 1) := Nat.two_pow_pos _
  unfold roundUp
  simp only []
  generalize 2 ^ (d - 1) = h at *
  rw [hh] at hr
  by_cases h1 : r < h
  · rw [Nat.mod_eq_of_lt h1]
    rcases Nat.mod_two_eq_zero_or_one m0 with hm | hm <;> cases neg <;> cases rm <;>
      simp [rup, hm] <;> boolOmega
  · rw [Nat.mod_eq_sub_mod (a := r) (b := h) (by omega), Nat.mod_eq_of_lt (a := r - h) (b := h) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one m0 with hm | hm <;> cases neg <;> cases rm <;>
      simp [rup, hm] <;> boolOmega

/-- The decision does not depend on how many zero bits `r` is padded with. -/
theorem roundUp_scale (rm : RM) (neg : Bool) (m0 r d k : Nat) (hd : 1 ≤ d) (hr : r < 2 ^ d) :
    roundUp rm neg m0 (r * 2 ^ k) (d + k) = roundUp rm neg m0 r d := by
  have hr' : r * 2 ^ k < 2 ^ (d + k) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hr (Nat.two_pow_pos k)
  rw [roundUp_eq rm neg m0 _ _ (by omega) hr', roundUp_eq rm neg m0 r d hd hr]
  have e : 2 ^ (d + k - 1) = 2 ^ (d - 1) * 2 ^ k := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mul_mod_mul_right]
  have hp := Nat.two_pow_pos k
  have h1 : (2 ^ (d - 1) * 2 ^ k ≤ r * 2 ^ k) ↔ 2 ^ (d - 1) ≤ r := Nat.mul_le_mul_right_iff hp
  have h2 : (r % 2 ^ (d - 1) * 2 ^ k ≠ 0) ↔ r % 2 ^ (d - 1) ≠ 0 := by
    constructor
    · intro h h0; apply h; rw [h0]; simp
    · intro h h0
      rcases Nat.mul_eq_zero.mp h0 with h0 | h0
      · exact h h0
      · omega
  simp only [h1, h2]


/-! ## Rounding a magnitude -/

theorem pow_toNat_add (k : Nat) (b : Int) (hb : 0 ≤ b) :
    2 ^ k * 2 ^ b.toNat = 2 ^ ((k : Int) + b).toNat := by
  rw [← Nat.pow_add]; congr 1; omega

theorem roundUp_zero (rm : RM) (neg : Bool) (m0 d : Nat) (hd : 1 ≤ d) :
    roundUp rm neg m0 0 d = false := by
  rw [roundUp_eq rm neg m0 0 d hd (Nat.two_pow_pos d)]
  cases rm <;> simp [rup]

/-- A value written with `k` more low zero bits rounds the same. -/
theorem roundMag_scale (sp : FSpec) (rm : RM) (neg : Bool) (M k : Nat) (X : Int) :
    roundMag sp rm neg (M * 2 ^ k) (X - k) = roundMag sp rm neg M X := by
  by_cases hM : M = 0
  · subst hM; simp [roundMag]
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have hMk : M * 2 ^ k ≠ 0 := Nat.mul_ne_zero hM (by omega)
  have hlog : Nat.log2 (M * 2 ^ k) = Nat.log2 M + k := by
    rw [Nat.log2_eq_iff hMk]
    have h1 := Nat.log2_self_le hM
    have h2 := @Nat.lt_log2_self M
    constructor
    · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h1
    · rw [show M.log2 + k + 1 = (M.log2 + 1) + k by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right h2 hp
  have hq : max sp.qmin ((X - k) + ((Nat.log2 M + k + 1 : Nat) : Int) - ((sp.f + 1 : Nat) : Int))
      = max sp.qmin (X + ((Nat.log2 M + 1 : Nat) : Int) - ((sp.f + 1 : Nat) : Int)) := by omega
  unfold roundMag
  rw [ite_neg' hM, ite_neg' hMk, hlog]
  simp only []
  rw [show Nat.log2 M + k + 1 = Nat.log2 M + 1 + k by omega] at hq
  generalize hqd : max sp.qmin (X + ((Nat.log2 M + 1 : Nat) : Int) - ((sp.f + 1 : Nat) : Int)) = q
    at hq
  rw [show Nat.log2 M + k + 1 = Nat.log2 M + 1 + k by omega, hq]
  have hqmin : sp.qmin ≤ q := by omega
  by_cases hA : q ≤ X - k
  · rw [ite_pos' hA, ite_pos' (show q ≤ X by omega), Nat.mul_assoc, pow_toNat_add _ _ (by omega)]
    congr 2; omega
  · by_cases hB : q ≤ X
    · rw [ite_neg' hA, ite_pos' hB]
      obtain ⟨e, he⟩ : ∃ e : Nat, (X - q).toNat = e := ⟨_, rfl⟩
      obtain ⟨d, hd⟩ : ∃ d : Nat, (q - (X - k)).toNat = d := ⟨_, rfl⟩
      have hk : k = e + d := by omega
      have hMd : M * 2 ^ k = M * 2 ^ e * 2 ^ d := by rw [hk, Nat.pow_add, Nat.mul_assoc]
      rw [hd, hMd, Nat.mul_div_cancel _ (Nat.two_pow_pos d), Nat.mul_mod_left,
        roundUp_zero rm neg _ d (by omega)]
      simp only [Bool.toNat_false, Nat.add_zero, Nat.mul_assoc]
      rw [pow_toNat_add e _ (by omega)]
      congr 2; omega
    · rw [ite_neg' hA, ite_neg' hB]
      obtain ⟨d, hd⟩ : ∃ d : Nat, (q - X).toNat = d := ⟨_, rfl⟩
      have hd1 : 1 ≤ d := by omega
      have hd' : (q - (X - k)).toNat = d + k := by omega
      rw [hd', hd, Nat.pow_add, Nat.mul_comm (2 ^ d) (2 ^ k), Nat.mul_comm M (2 ^ k),
        Nat.mul_div_mul_left _ _ hp, Nat.mul_mod_mul_left]
      rw [Nat.mul_comm (2 ^ k) (M % 2 ^ d),
        roundUp_scale rm neg _ _ d k hd1 (Nat.mod_lt _ (Nat.two_pow_pos d))]

/-- The significand of a normal result: the top `f + 1` bits of the
normalised `n`-bit significand `M`, rounded. -/
theorem roundMag_normal (sp : FSpec) (rm : RM) (neg : Bool) (n M : Nat) (e : Int)
    (hn : sp.f + 3 ≤ n) (h1 : 2 ^ (n - 1) ≤ M) (h2 : M < 2 ^ n)
    (he : 1 - (sp.bias : Int) ≤ e) :
    roundMag sp rm neg M (e - ((n : Int) - 1)) =
      (M / 2 ^ (n - (sp.f + 1)) +
        (roundUp rm neg (M / 2 ^ (n - (sp.f + 1))) (M % 2 ^ (n - (sp.f + 1)))
          (n - (sp.f + 1))).toNat) * 2 ^ (e + sp.bias - 1).toNat := by
  have hM : M ≠ 0 := by
    have := Nat.two_pow_pos (n - 1); omega
  have hlog : Nat.log2 M = n - 1 := by
    rw [Nat.log2_eq_iff hM]; rw [show n - 1 + 1 = n by omega]; exact ⟨h1, h2⟩
  unfold roundMag
  rw [ite_neg' hM, hlog]
  have hq : max sp.qmin (e - ((n : Int) - 1) + ((n - 1 + 1 : Nat) : Int) - ((sp.f + 1 : Nat) : Int))
      = e - sp.f := by
    unfold FSpec.qmin; omega
  rw [hq]
  have hnq : ¬ ((e - sp.f : Int) ≤ e - ((n : Int) - 1)) := by omega
  rw [ite_neg' hnq]
  have hd : (e - sp.f - (e - ((n : Int) - 1))).toNat = n - (sp.f + 1) := by omega
  have hq' : (e - sp.f - sp.qmin : Int) = e + sp.bias - 1 := by unfold FSpec.qmin; omega
  rw [hd, hq']

/-- Dropping `dist` bits with sticky: the low bit of the result is set if
any dropped bit, or the lowest kept bit, is set (`sticky_right_shift`,
then `denormalisedFraction[0] |= sticky_bit`). -/
def denormVal (F dist : Nat) : Nat :=
  2 * (F / 2 ^ dist / 2) + (if F / 2 ^ dist % 2 = 1 ∨ F % 2 ^ dist ≠ 0 then 1 else 0)

theorem mod_ne_zero_iff (a P : Nat) (_hP : 0 < P) (ha : a < 2 * P) :
    a % P ≠ 0 ↔ ¬ (a = 0 ∨ a = P) := by
  by_cases h : a < P
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (a := a) (b := P) (by omega),
      Nat.mod_eq_of_lt (a := a - P) (b := P) (by omega)]
    omega

theorem denormVal_eq (F dist : Nat) :
    denormVal F dist =
      F / 2 ^ dist + (if F / 2 ^ dist % 2 = 0 ∧ F % 2 ^ dist ≠ 0 then 1 else 0) := by
  unfold denormVal
  split <;> split <;> omega

/-- The quotient and remainder of the denormalised significand when `x ≥ 2`
low bits are dropped. -/
theorem denormVal_divmod (F dist x : Nat) (hx : 2 ≤ x) :
    denormVal F dist / 2 ^ x = F / 2 ^ (dist + x) ∧
    ∃ e, e ≤ 1 ∧ denormVal F dist % 2 ^ x = F / 2 ^ dist % 2 ^ x + e ∧
      F / 2 ^ dist % 2 ^ x + e < 2 ^ x ∧
      (e = 1 ↔ (F / 2 ^ dist % 2 ^ x % 2 = 0 ∧ F % 2 ^ dist ≠ 0)) := by
  have hK : 2 ^ x = 2 * 2 ^ (x - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hpos : 0 < 2 ^ x := Nat.two_pow_pos x
  have hmod2 : F / 2 ^ dist % 2 ^ x % 2 = F / 2 ^ dist % 2 := by
    apply Nat.mod_mod_of_dvd; rw [hK]; exact Nat.dvd_mul_right _ _
  have hlt := Nat.mod_lt (F / 2 ^ dist) hpos
  have hdm := Nat.div_add_mod (F / 2 ^ dist) (2 ^ x)
  rw [denormVal_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  generalize F / 2 ^ dist = Q at *
  generalize F % 2 ^ dist = low
  generalize 2 ^ (x - 1) = P at hK
  generalize ha : Q % 2 ^ x = a at *
  obtain ⟨e, he⟩ : ∃ e, e = (if Q % 2 = 0 ∧ low ≠ 0 then 1 else 0) := ⟨_, rfl⟩
  rw [← he]
  have he1 : e ≤ 1 := by rw [he]; split <;> omega
  have hae : a + e < 2 ^ x := by rw [he]; split <;> omega
  have hq : 2 ^ x * (Q / 2 ^ x) + a = Q := by rw [← ha]; exact Nat.div_add_mod Q (2 ^ x)
  have h3 : (Q + e) / 2 ^ x = Q / 2 ^ x ∧ (Q + e) % 2 ^ x = a + e := by
    have : Q + e = 2 ^ x * (Q / 2 ^ x) + (a + e) := by omega
    rw [this]
    refine ⟨by rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hae]; rfl, ?_⟩
    rw [Nat.mul_comm (2 ^ x)]
    exact Nat.mul_add_mod_of_lt hae
  refine ⟨?_, e, he1, h3.2, hae, ?_⟩
  · exact h3.1
  · rw [he]; split <;> omega

theorem ge_iff_of_lt (D P low a : Nat) (_hD : 0 < D) (hl : low < D) :
    D * P ≤ low + D * a ↔ P ≤ a := by
  constructor
  · intro h
    by_cases hc : P ≤ a
    · exact hc
    · have h1 : a + 1 ≤ P := by omega
      have h2 : D * (a + 1) ≤ D * P := Nat.mul_le_mul_left D h1
      rw [Nat.mul_add] at h2
      omega
  · intro h
    have := Nat.mul_le_mul_left D h
    omega

theorem mod_mul_ne_zero_iff (D P low a : Nat) (hD : 0 < D) (hl : low < D) :
    (low + D * a) % (D * P) ≠ 0 ↔ (low ≠ 0 ∨ a % P ≠ 0) := by
  rw [Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl,
    Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hl, Nat.zero_add]
  constructor
  · intro h
    by_cases h1 : low = 0
    · right; intro h2; apply h; rw [h1, h2]; simp
    · left; exact h1
  · intro h h0
    have : low = 0 ∧ D * (a % P) = 0 := by omega
    rcases Nat.mul_eq_zero.mp this.2 with h3 | h3
    · omega
    · rcases h with h | h
      · exact h this.1
      · exact h h3

/-- Dropping bits after the sticky shift gives the same decision as
dropping them all at once. -/
theorem denormVal_roundUp (rm : RM) (neg : Bool) (F dist x : Nat) (hx : 2 ≤ x) :
    roundUp rm neg (denormVal F dist / 2 ^ x) (denormVal F dist % 2 ^ x) x =
      roundUp rm neg (F / 2 ^ (dist + x)) (F % 2 ^ (dist + x)) (dist + x) := by
  obtain ⟨hdiv, e, he1, hmod, hlt, hecond⟩ := denormVal_divmod F dist x hx
  have hK : 2 ^ x = 2 * 2 ^ (x - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hP2 : 2 ^ (x - 1) % 2 = 0 := by
    have : 2 ^ (x - 1) = 2 * 2 ^ (x - 2) := by rw [← Nat.pow_succ']; congr 1; omega
    omega
  have hDpos : 0 < 2 ^ dist := Nat.two_pow_pos dist
  have hPpos : 0 < 2 ^ (x - 1) := Nat.two_pow_pos _
  have hlow := Nat.mod_lt F hDpos
  have hamod := Nat.mod_lt (F / 2 ^ dist) (Nat.two_pow_pos x)
  rw [hdiv, hmod, roundUp_eq rm neg _ _ _ (by omega) (by omega),
    roundUp_eq rm neg _ _ _ (by omega) (Nat.mod_lt _ (Nat.two_pow_pos _))]
  have hr : F % 2 ^ (dist + x) = F % 2 ^ dist + 2 ^ dist * (F / 2 ^ dist % 2 ^ x) := by
    rw [Nat.pow_add, Nat.mod_mul]
  have hexp : 2 ^ (dist + x - 1) = 2 ^ dist * 2 ^ (x - 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hr, hexp]
  generalize F / 2 ^ dist % 2 ^ x = a at *
  generalize F % 2 ^ dist = low at *
  have hg := ge_iff_of_lt (2 ^ dist) (2 ^ (x - 1)) low a hDpos hlow
  have hs := mod_mul_ne_zero_iff (2 ^ dist) (2 ^ (x - 1)) low a hDpos hlow
  have h1 := mod_ne_zero_iff (a + e) (2 ^ (x - 1)) hPpos (by omega)
  have h2 := mod_ne_zero_iff a (2 ^ (x - 1)) hPpos (by omega)
  have hg' : decide (2 ^ (x - 1) ≤ a + e) = decide (2 ^ dist * 2 ^ (x - 1) ≤ low + 2 ^ dist * a) := by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; rw [hg]; omega
  have hs' : decide ((a + e) % 2 ^ (x - 1) ≠ 0) =
      decide ((low + 2 ^ dist * a) % (2 ^ dist * 2 ^ (x - 1)) ≠ 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; rw [hs, h1, h2]; omega
  rw [hg', hs']

/-- The significand of a subnormal result: shift right by `dist ≥ 1` with
a sticky bit, drop the low bits, round. -/
theorem roundMag_subnormal (sp : FSpec) (rm : RM) (neg : Bool) (n M dist : Nat)
    (hn : sp.f + 3 ≤ n) (h1 : 2 ^ (n - 1) ≤ M) (h2 : M < 2 ^ n) (hd : 1 ≤ dist) :
    roundMag sp rm neg M ((1 - (sp.bias : Int) - dist) - ((n : Int) - 1)) =
      denormVal M dist / 2 ^ (n - (sp.f + 1)) +
        (roundUp rm neg (denormVal M dist / 2 ^ (n - (sp.f + 1)))
          (denormVal M dist % 2 ^ (n - (sp.f + 1))) (n - (sp.f + 1))).toNat := by
  have hM : M ≠ 0 := by
    have := Nat.two_pow_pos (n - 1); omega
  have hlog : Nat.log2 M = n - 1 := by
    rw [Nat.log2_eq_iff hM]; rw [show n - 1 + 1 = n by omega]; exact ⟨h1, h2⟩
  unfold roundMag
  rw [ite_neg' hM, hlog]
  have hq : max sp.qmin ((1 - (sp.bias : Int) - dist) - ((n : Int) - 1) +
      ((n - 1 + 1 : Nat) : Int) - ((sp.f + 1 : Nat) : Int)) = sp.qmin := by
    unfold FSpec.qmin; omega
  rw [hq]
  have hnq : ¬ (sp.qmin ≤ (1 - (sp.bias : Int) - dist) - ((n : Int) - 1)) := by
    unfold FSpec.qmin; omega
  rw [ite_neg' hnq]
  have hdd : (sp.qmin - ((1 - (sp.bias : Int) - dist) - ((n : Int) - 1))).toNat
      = dist + (n - (sp.f + 1)) := by unfold FSpec.qmin; omega
  rw [hdd, Int.sub_self, Int.toNat_zero]
  rw [denormVal_roundUp rm neg M dist _ (by omega),
    (denormVal_divmod M dist _ (by omega)).1]
  simp

/-! ## The C++ against IEEE 754 -/

/-- The C++ rounds like IEEE 754 in every mode but round-ties-to-away. -/
theorem roundValCpp_eq_roundVal (sp : FSpec) (rm : RM) (x : XVal) (h : rm ≠ .away) :
    roundValCpp sp rm x = roundVal sp rm x := by
  cases x with
  | nan => rfl
  | inf s => rfl
  | fin s M X =>
    unfold roundValCpp roundVal roundValWith
    cases rm <;> simp [overflowToInf, overflowToInfCpp] at h ⊢ <;> rfl

/-- Under round-ties-to-away they differ exactly when the result overflows:
IEEE 754 gives an infinity, the C++ the largest finite value (finding G1). -/
theorem roundValCpp_away (sp : FSpec) (x : XVal) :
    roundValCpp sp .away x = roundVal sp .away x ∨
    ∃ s M X, x = .fin s M X ∧ sp.maxN < roundMag sp .away s M X ∧
      roundVal sp .away x = .inf s ∧ roundValCpp sp .away x = .fin s sp.maxN := by
  cases x with
  | nan => exact Or.inl rfl
  | inf s => exact Or.inl rfl
  | fin s M X =>
    by_cases h : roundMag sp .away s M X ≤ sp.maxN
    · left; simp [roundValCpp, roundVal, roundValWith, h]
    · right
      refine ⟨s, M, X, rfl, by omega, ?_, ?_⟩ <;>
        simp [roundValCpp, roundVal, roundValWith, h, overflowToInf, overflowToInfCpp]

end Floatbv
