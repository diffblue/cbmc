/-
Module: Widths of the results of the multiplier and the divider

`mul` and `div` pass the results of `unsigned_multiplier` and
`unsigned_divider` on to the rounder, whose preconditions are about widths.
The widths do not depend on the assignment, so they are proved here without
the `propt` laws.
-/

import Floatbv.Proof.Normalize

namespace Floatbv

open Flattening

variable (P : PropIface)

theorem muldiv_sumProducts_length (n : Nat) : ∀ (acc : Bv) (pps : List Bv) (s : P.St),
    acc.length = n → (∀ pp ∈ pps, pp.length = n) → (sumProducts P acc pps s).1.length = n
  | acc, [], s, hl, _ => by simp [sumProducts, hl]
  | acc, pp :: pps, s, hl, hpl => by
    simp only [sumProducts]
    have hlp : acc.length = pp.length := by rw [hl, hpl pp (List.mem_cons_self ..)]
    exact muldiv_sumProducts_length n _ pps _ (by
      rw [add, addSub_length P _ _ _ _ hlp, hl]) (fun q hq => hpl q (List.mem_cons_of_mem _ hq))

theorem muldiv_plainMultiplier_length (a b : Bv) (s : P.St) (hl : a.length = b.length) :
    (plainMultiplier P a b s).1.length = a.length := by
  unfold plainMultiplier
  dsimp only
  split
  · simp [zeros]
  · next pp rest heq =>
    have hlens : ∀ q ∈ pp :: rest, q.length = a.length := by
      rw [← heq]; exact partialProducts_length P b a.length hl.symm a 0 s (by simp)
    exact muldiv_sumProducts_length P a.length pp rest _ (hlens pp (List.mem_cons_self ..))
      (fun q hq => hlens q (List.mem_cons_of_mem _ hq))

theorem muldiv_unsignedMultiplier_length :
    ∀ (m : Nat) (a b : Bv) (s : P.St), mulMeasure a b = m → a.length = b.length →
      (unsignedMultiplier P a b s).1.length = a.length := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro a b s hm hl
  rw [unsignedMultiplier]
  dsimp only
  have hxl : (if isConstant b = true then b else a).length = a.length := by split <;> simp [hl]
  have hyl : (if isConstant b = true then a else b).length = a.length := by split <;> simp [hl]
  have hxm : mulMeasure a b = ones (if isConstant b = true then b else a) := by
    unfold mulMeasure; split <;> rfl
  generalize (if isConstant b = true then b else a) = x at hxl hxm ⊢
  generalize (if isConstant b = true then a else b) = y at hyl ⊢
  split
  · next hcy =>
    split
    · next hlt =>
      have hnm : mulMeasure (negate P x s).1 y = ones (negate P x s).1 := by
        unfold mulMeasure; rw [hcy.2]; rfl
      have hlt' : mulMeasure (negate P x s).1 y < m := by rw [hnm, ← hm, hxm]; omega
      have := ih _ hlt' (negate P x s).1 y (negate P x s).2 rfl
        (by rw [negate_length, hxl, hyl])
      rw [negate_length, this, negate_length, hxl]
    · rw [muldiv_plainMultiplier_length P _ _ _ (by rw [hxl, hyl]), hxl]
  · rw [muldiv_plainMultiplier_length P _ _ _ (by rw [hxl, hyl]), hxl]

theorem muldiv_unsignedDivider_length (a b : Bv) (s : P.St) :
    (unsignedDivider P a b s).1.1.length = a.length ∧
    (unsignedDivider P a b s).1.2.length = a.length := by
  unfold unsignedDivider
  split
  · exact ⟨length_buildConstant _ _, length_buildConstant _ _⟩
  · exact ⟨newVariables_length P _ _, newVariables_length P _ _⟩

end Floatbv
