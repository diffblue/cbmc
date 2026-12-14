/-
Module: the rounding decision on bits, and shifting by a sticky bit

`roundUp` of `Spec/Round.lean` depends on the dropped bits `r` only through
the rounding bit (bit `d - 1`), the sticky bit (`r % 2^(d-1) ≠ 0`) and the
lowest kept bit.  This module states that (`roundUp_bits`) and shows that
these three are unchanged when the dropped bits are first shifted right
with a sticky bit (`denorm_triple`) or when the value is scaled by a power of
two (`scale_triple`).
-/

import FloatBv.Proof.RounderFinish

namespace FloatBv

open Flattening Floatbv

/-- The decision as a function of the rounding bit, the lowest kept bit and
the sticky bit (the shape of `fraction_rounding_decision`). -/
def bitsDec (rm : RM) (s rb lsb st : Bool) : Bool :=
  match rm with
  | .even => rb && (lsb || st)
  | .plusInf => !s && (rb || st)
  | .minusInf => s && (rb || st)
  | .zero => false
  | .away => rb

theorem roundUp_bits (rm : RM) (s : Bool) (m0 v d : Nat) (hd : 1 ≤ d) :
    roundUp rm s m0 (v % 2 ^ d) d =
      bitsDec rm s (decide (v / 2 ^ (d - 1) % 2 = 1)) (decide (m0 % 2 = 1))
        (decide (v % 2 ^ (d - 1) ≠ 0)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hmod : v % 2 ^ (k + 1) = v % 2 ^ k + 2 ^ k * (v / 2 ^ k % 2) := Nat.mod_pow_succ
  have hlt : v % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hP := Nat.two_pow_pos k
  simp only [Nat.add_sub_cancel]
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ k) with hc | hc <;>
  rcases Nat.mod_two_eq_zero_or_one m0 with hl | hl <;>
  cases rm <;>
  simp [roundUp, bitsDec, hc, hl] <;>
  (by_cases ht : v % 2 ^ k = 0 <;> (try simp [ht]) <;> (try omega))

theorem bitsDec_false (rm : RM) (s lsb : Bool) : bitsDec rm s false lsb false = false := by
  cases rm <;> simp [bitsDec]

/-- Or-ing a bit into bit 0. -/
theorem or_small_div (Y t : Nat) (ht : t ≤ 1) : (Y ||| t) / 2 = Y / 2 := by
  rw [Nat.or_div_two, Nat.div_eq_of_lt (by omega : t < 2)]
  simp

theorem or_small_mod (Y t : Nat) (ht : t ≤ 1) : (Y ||| t) % 2 = (Y % 2 ||| t) := by
  rw [Nat.or_mod_two, Nat.mod_eq_of_lt (by omega : t < 2)]

/-- The three decision inputs of `R = (A / 2^D) ||| sticky` are those of `A` with `D + extra`
bits dropped. -/
theorem denorm_triple (A D extra : Nat) (hx : 2 ≤ extra) :
    let R := (A / 2 ^ D) ||| (if A % 2 ^ D = 0 then 0 else 1)
    R / 2 ^ extra = A / 2 ^ (D + extra) ∧
    R / 2 ^ (extra - 1) % 2 = A / 2 ^ (D + extra - 1) % 2 ∧
    decide (R % 2 ^ (extra - 1) ≠ 0) = decide (A % 2 ^ (D + extra - 1) ≠ 0) := by
  intro R
  have hst : (if A % 2 ^ D = 0 then 0 else 1) ≤ 1 := by split <;> omega
  have hRd := or_small_div (A / 2 ^ D) _ hst
  have hRm := or_small_mod (A / 2 ^ D) _ hst
  obtain ⟨i, hi⟩ : ∃ i, extra = i + 2 := ⟨extra - 2, by omega⟩
  have e1 : A / 2 ^ (D + extra) = A / 2 ^ D / 2 ^ extra := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  have e2 : A / 2 ^ (D + extra - 1) = A / 2 ^ D / 2 ^ (extra - 1) := by
    rw [show D + extra - 1 = D + (extra - 1) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  have hdiv : ∀ j, 1 ≤ j → R / 2 ^ j = A / 2 ^ D / 2 ^ j := by
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    show (R / 2) / 2 ^ j' = _
    rw [hRd]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact hdiv _ (by omega)
  · rw [e2, hdiv _ (by omega)]
  · rw [show D + extra - 1 = D + (extra - 1) by omega]
    have hsplit := (div_mod_split A D (extra - 1)).2
    rw [hsplit]
    obtain ⟨j, hj⟩ : ∃ j, extra - 1 = j + 1 := ⟨extra - 2, by omega⟩
    rw [hj]
    have hmodR : R % 2 ^ (j + 1) = R % 2 + 2 * (R / 2 % 2 ^ j) := by
      rw [Nat.pow_succ', Nat.mod_mul]
    have hmodY : A / 2 ^ D % 2 ^ (j + 1) = A / 2 ^ D % 2 + 2 * (A / 2 ^ D / 2 % 2 ^ j) := by
      rw [Nat.pow_succ', Nat.mod_mul]
    rw [hmodR, hRd, hRm, hmodY]
    rcases Nat.mod_two_eq_zero_or_one (A / 2 ^ D) with h0 | h0 <;>
    by_cases hz : A % 2 ^ D = 0 <;>
    by_cases hq : A / 2 ^ D / 2 % 2 ^ j = 0 <;>
    simp [h0, hz, hq]

theorem inc_eq (rm : RM) (neg : Bool) (A D extra R : Nat) (hx : 2 ≤ extra)
    (hR : R = (A / 2 ^ D) ||| (if A % 2 ^ D = 0 then 0 else 1)) :
    roundUp rm neg (R / 2 ^ extra) (R % 2 ^ extra) extra =
      roundUp rm neg (A / 2 ^ (D + extra)) (A % 2 ^ (D + extra)) (D + extra) := by
  subst hR
  obtain ⟨h1, h2, h3⟩ := denorm_triple A D extra hx
  rw [roundUp_bits _ _ _ _ _ (by omega), roundUp_bits _ _ _ _ _ (by omega)]
  rw [show D + extra - 1 = D + extra - 1 from rfl]
  have h4 : (decide ((A / 2 ^ D ||| if A % 2 ^ D = 0 then 0 else 1) / 2 ^ (extra - 1) % 2 = 1)) =
      decide (A / 2 ^ (D + extra - 1) % 2 = 1) := by rw [h2]
  rw [h4, h3, h1]

/-- Scaling `M` by `2^s` and dropping `d + s` bits is dropping `d` bits. -/
theorem scale_inc (rm : RM) (neg : Bool) (M s d : Nat) (hd : 1 ≤ d) :
    roundUp rm neg (M * 2 ^ s / 2 ^ (d + s)) (M * 2 ^ s % 2 ^ (d + s)) (d + s) =
      roundUp rm neg (M / 2 ^ d) (M % 2 ^ d) d := by
  have hP := Nat.two_pow_pos s
  rw [roundUp_bits _ _ _ _ _ (by omega), roundUp_bits _ _ _ _ _ hd]
  have e1 : M * 2 ^ s / 2 ^ (d + s) = M / 2 ^ d := by
    rw [Nat.pow_add, Nat.mul_div_mul_right _ _ hP]
  have e2 : M * 2 ^ s / 2 ^ (d + s - 1) = M / 2 ^ (d - 1) := by
    rw [show d + s - 1 = (d - 1) + s by omega, Nat.pow_add, Nat.mul_div_mul_right _ _ hP]
  have e3 : M * 2 ^ s % 2 ^ (d + s - 1) = (M % 2 ^ (d - 1)) * 2 ^ s := by
    rw [show d + s - 1 = (d - 1) + s by omega, Nat.pow_add, Nat.mul_mod_mul_right]
  rw [e1, e2, e3]
  have : decide ((M % 2 ^ (d - 1)) * 2 ^ s ≠ 0) = decide (M % 2 ^ (d - 1) ≠ 0) := by
    by_cases h : M % 2 ^ (d - 1) = 0
    · simp [h]
    · have : (M % 2 ^ (d - 1)) * 2 ^ s ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero h) hP)
      simp [h, this]
  rw [this]

/-- Dropping at most as many bits as were shifted in drops nothing that is set. -/
theorem exact_inc (M s T : Nat) (hle : T ≤ s) :
    M * 2 ^ s / 2 ^ T = M * 2 ^ (s - T) ∧ M * 2 ^ s % 2 ^ T = 0 := by
  have h : M * 2 ^ s = M * 2 ^ (s - T) * 2 ^ T := by
    rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have hP := Nat.two_pow_pos T
  rw [h]
  exact ⟨Nat.mul_div_cancel _ hP, Nat.mul_mod_left _ _⟩

/-- The overflow threshold in numbers: `Q = 2^f`, `m = maxExp - 2`, and `c` the exponent
of the unit the fraction `MN ∈ [Q, 2Q]` is scaled by. -/
theorem overflow_nat (Q m c MN : Nat) (hQ : 1 ≤ Q) (h1 : Q ≤ MN) (h2 : MN ≤ 2 * Q) :
    (m + 1 ≤ c + (if MN = 2 * Q then 1 else 0)) ↔ (2 * Q - 1) * 2 ^ m < MN * 2 ^ c := by
  have hP := Nat.two_pow_pos m
  have hlt : (2 * Q - 1) * 2 ^ m < 2 * Q * 2 ^ m :=
    Nat.mul_lt_mul_of_pos_right (by omega) hP
  constructor
  · intro h
    by_cases hc : m + 1 ≤ c
    · have h3 : 2 ^ (m + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hc
      have h4 : Q * 2 ^ (m + 1) ≤ MN * 2 ^ c := Nat.mul_le_mul h1 h3
      have h5 : Q * 2 ^ (m + 1) = 2 * Q * 2 ^ m := by rw [Nat.pow_succ']; ac_rfl
      omega
    · have hMN : MN = 2 * Q := by
        by_cases e : MN = 2 * Q
        · exact e
        · simp [e] at h; omega
      have hcm : c = m := by simp [hMN] at h; omega
      rw [hMN, hcm]; exact hlt
  · intro h
    refine Nat.le_of_not_lt (fun hn => ?_)
    by_cases hc : c + 1 ≤ m
    · have h3 : 2 ^ (c + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hc
      have h4 : MN * 2 ^ c ≤ 2 * Q * 2 ^ c := Nat.mul_le_mul_right _ h2
      have h5 : 2 * Q * 2 ^ c * 2 ≤ 2 * Q * 2 ^ m := by
        have e : 2 * Q * 2 ^ c * 2 = 2 * Q * 2 ^ (c + 1) := by rw [Nat.pow_succ]; ac_rfl
        rw [e]; exact Nat.mul_le_mul_left _ h3
      have h6 : Q * 2 ^ m ≤ (2 * Q - 1) * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
      have h7 : 2 * Q * 2 ^ m = Q * 2 ^ m * 2 := by ac_rfl
      omega
    · have hcm : c = m := by
        by_cases e : MN = 2 * Q
        · simp [e] at hn; omega
        · simp [e] at hn; omega
      have hMN : MN ≠ 2 * Q := by
        intro e; simp [e] at hn; omega
      have : MN * 2 ^ c ≤ (2 * Q - 1) * 2 ^ m := by
        rw [hcm]; exact Nat.mul_le_mul_right _ (by omega)
      omega

variable (sp : FSpec)

theorem maxN_eq : sp.maxN = (2 ^ (sp.f + 1) - 1) * 2 ^ (sp.maxExp - 2) := by
  have hmx := maxExp_ge3 sp
  unfold FSpec.maxN
  rw [scaledMag_hidden _ _ _ (by omega)]
  have : 2 ^ (sp.f + 1) = 2 * 2 ^ sp.f := by rw [Nat.pow_succ']
  have hP := Nat.two_pow_pos sp.f
  rw [show 2 ^ sp.f + (2 ^ sp.f - 1) = 2 ^ (sp.f + 1) - 1 by omega,
    show sp.maxExp - 1 - 1 = sp.maxExp - 2 by omega]

theorem maxExp_bias_eq : sp.maxExp = sp.bias + 2 ^ (sp.e - 1) := by
  have := sp.he
  have h1 : 2 ^ sp.e = 2 * 2 ^ (sp.e - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have h2 : 2 ^ 1 ≤ 2 ^ (sp.e - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have : sp.maxExp = 2 ^ sp.e - 1 := rfl
  have : sp.bias = 2 ^ (sp.e - 1) - 1 := rfl
  omega

end FloatBv
