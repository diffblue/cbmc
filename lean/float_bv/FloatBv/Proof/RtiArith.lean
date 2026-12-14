/-
Module: the arithmetic of rounding a fraction to an integer in place

`round_to_integral` clears the `dr` low bits of the pattern of a value with
exponent field `E ≥ 1` and adds `2^dr` when it rounds up.  On the key
`F + 2^f * E` of the pattern, that is `rti_arith`: the result is the pattern
of the integer `I = (2^f + F) / 2^dr + c`, `I * 2^(dr + E - 1)` in units of
the smallest subnormal, with a carry into the exponent field when
`I = 2^(f + 1 - dr)`.
-/

import Floatbv.Proof.Relation
import Flattening.Proof.Basic

namespace FloatBv

open Flattening Floatbv

theorem rti_arith (f e E F dr c : Nat) (hF : F < 2 ^ f) (hE1 : 1 ≤ E) (hEmax : E + 1 ≤ 2 ^ e - 1)
    (hdr1 : 1 ≤ dr) (hdr : dr ≤ f) (hc : c ≤ 1) :
    let q := (2 ^ f + F) / 2 ^ dr
    let K1 := (F + 2 ^ f * E) - F % 2 ^ dr + c * 2 ^ dr
    ∃ E1 F1, K1 = F1 + 2 ^ f * E1 ∧ F1 < 2 ^ f ∧ E1 < 2 ^ e ∧
      ((E1 = E ∧ scaledMag f E1 F1 = (q + c) * 2 ^ (dr + E - 1)) ∨
       (E1 = E + 1 ∧ F1 = 0 ∧ scaledMag f E1 F1 = (q + c) * 2 ^ (dr + E - 1))) := by
  intro q K1
  obtain ⟨E', rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A, 2 ^ f = A * 2 ^ dr :=
    ⟨2 ^ (f - dr), by rw [← Nat.pow_add]; congr 1; omega⟩
  have hP := Nat.two_pow_pos dr
  have hG : 2 ^ f = 2 ^ f := rfl
  have hf1 : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ']
  have hr : F % 2 ^ dr < 2 ^ dr := Nat.mod_lt _ hP
  have hrF : F % 2 ^ dr ≤ F := Nat.mod_le _ _
  have hYmod : (2 ^ f + F) % 2 ^ dr = F % 2 ^ dr := by
    rw [hA, Nat.add_comm, Nat.add_mul_mod_self_right]
  have hq : q * 2 ^ dr + F % 2 ^ dr = 2 ^ f + F := by
    have := Nat.div_add_mod (2 ^ f + F) (2 ^ dr)
    rw [hYmod] at this
    show (2 ^ f + F) / 2 ^ dr * 2 ^ dr + _ = _
    rw [Nat.mul_comm]; exact this
  -- I = q + c lies between 2^(f-dr) and 2^(f+1-dr)
  have hqA : A ≤ q := by
    refine Nat.le_of_not_lt fun h => ?_
    have h1 : (q + 1) * 2 ^ dr ≤ A * 2 ^ dr := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hq2 : q < 2 * A := by
    refine Nat.lt_of_not_le fun h => ?_
    have h1 : 2 * A * 2 ^ dr ≤ q * 2 ^ dr := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_assoc, ← hA] at h1
    omega
  have hK1 : K1 = (q + c) * 2 ^ dr + 2 ^ f * E' := by
    show (F + 2 ^ f * (E' + 1)) - F % 2 ^ dr + c * 2 ^ dr = _
    rw [Nat.mul_succ, Nat.add_mul]
    omega
  generalize hG' : 2 ^ f = G at *
  generalize hP' : 2 ^ dr = P at *
  have hPA : (q + c) * P = q * P + c * P := Nat.add_mul _ _ _
  have hAP : A * P = G := hA.symm
  have hGpos : 0 < G := by rw [← hG']; exact Nat.two_pow_pos f
  by_cases hI : q + c < 2 * A
  · -- no carry
    have h1 : A * P ≤ (q + c) * P := Nat.mul_le_mul_right _ (by omega)
    have h2 : (q + c) * P < 2 * A * P := Nat.mul_lt_mul_of_pos_right hI hP
    rw [Nat.mul_assoc, hAP] at h2
    refine ⟨E' + 1, (q + c) * P - G, ?_, by omega, ?_, Or.inl ⟨rfl, ?_⟩⟩
    · rw [hK1, Nat.mul_succ]; omega
    · have : E' + 2 ≤ 2 ^ e := by have := Nat.two_pow_pos e; omega
      omega
    · unfold scaledMag
      rw [ite_neg' (by omega), hG', show G + ((q + c) * P - G) = (q + c) * P by omega,
        show dr + (E' + 1) - 1 = dr + E' by omega, Nat.pow_add, hP', Nat.mul_assoc]
      simp
  · -- carry
    have hI2 : q + c = 2 * A := by omega
    refine ⟨E' + 2, 0, ?_, hGpos, ?_, Or.inr ⟨rfl, rfl, ?_⟩⟩
    · rw [hK1, hI2, Nat.mul_assoc, hAP, Nat.mul_succ, Nat.mul_succ]; omega
    · omega
    · unfold scaledMag
      rw [ite_neg' (by omega), hG', hI2, show dr + (E' + 1) - 1 = dr + E' by omega, Nat.pow_add, hP',
        show E' + 2 - 1 = E' + 1 by omega, Nat.pow_succ, Nat.add_zero, Nat.mul_assoc, ← hAP]
      ac_rfl

end FloatBv
