/-
Module: `add_sub`, the sum stage

`addSub_sum_enc`: `bv_utils.add_sub(a, b, subtract_lit)` of two `n`-bit
operands that are below `2^(n-2)` is their exact signed sum, as a
two's-complement number.  `addSubShift_le`: the aligned smaller operand does
not exceed `8 * F`.
-/

import Floatbv.Proof.AddSubShift

namespace Floatbv

open Flattening

variable (P : PropIface)

theorem addSubShift_le (y dl : Nat) : addSubShift y dl ≤ y := by
  unfold addSubShift
  have hD : 0 < 2 ^ dl := Nat.two_pow_pos dl
  by_cases h : y % 2 ^ dl ≠ 0 ∧ y / 2 ^ dl % 2 = 0
  · rw [ite_pos' h]
    have h1 : 2 ≤ 2 ^ dl := by
      rcases Nat.eq_zero_or_pos dl with h0 | h0
      · subst h0; exact absurd (by rw [Nat.pow_zero]; exact Nat.mod_one y) h.1
      · have : 2 ^ 1 ≤ 2 ^ dl := Nat.pow_le_pow_right (by decide) h0
        simpa using this
    have h2 : y / 2 ^ dl ≤ y / 2 := Nat.div_le_div_left h1 (by decide)
    have h3 : y ≠ 0 := by intro h0; simp [h0] at h
    omega
  · rw [ite_neg' h]; exact Nat.div_le_self _ _

theorem addSubLit_length (a b : Bv) (c : Lit) (s : P.St) (hl : a.length = b.length) :
    (addSubLit P a b c s).1.length = a.length := by
  unfold addSubLit
  have h1 : (select P c (inverted b) b s).1.length = b.length := by
    rw [select_length P _ _ _ _ (by simp)]; simp
  exact adder_length P _ _ _ _ (by rw [h1, hl])

theorem addSub_sum_enc {s : P.St} {a b : Bv} {c : Lit} (n : Nat) (hn : 3 ≤ n)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b)
    (hc : c.Below (P.next s)) (hal : a.length = n) (hbl : b.length = n) :
    Encodes P s (addSubLit P a b c s) (fun _ => True)
      (fun σ r => r.length = n ∧
        (toNat σ a < 2 ^ (n - 2) → toNat σ b < 2 ^ (n - 2) →
          toInt σ r = (toNat σ a : Int) + (if c.eval σ then -(toNat σ b : Int) else toNat σ b))) := by
  refine (addSubLit_enc P (by rw [hal, hbl]) ha hb hc).mono ?_
  intro σ _ ⟨hl, hv⟩
  refine ⟨by rw [hl, hal], fun h1 h2 => ?_⟩
  rw [hal] at hv
  generalize (addSubLit P a b c s).1 = r at *
  have hp : (2 : Int) ^ (n - 2) * 4 = 2 ^ n := by
    rw [show n = (n - 2) + 2 by omega, Int.pow_add]; simp
  have hp2 : (2 : Int) ^ (n - 1) * 2 = 2 ^ n := by
    rw [show n = (n - 1) + 1 by omega, Int.pow_succ]; simp
  have hA : (toNat σ a : Int) < 2 ^ (n - 2) := by exact_mod_cast h1
  have hB : (toNat σ b : Int) < 2 ^ (n - 2) := by exact_mod_cast h2
  have hn1 : n = (n - 1) + 1 := by omega
  refine toInt_of_emod σ r (n - 1) (by rw [hl]; omega) _ ?_ ?_ ?_
  · rw [show n - 1 + 1 = n by omega, hv]
  · cases c.eval σ <;> simp <;> omega
  · cases c.eval σ <;> simp <;> omega

end Floatbv
