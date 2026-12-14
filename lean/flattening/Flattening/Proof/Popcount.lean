/-
Module: `address_bits`

`addressBits_spec`: `address_bits(size)` is the least `k >= 1` with
`size <= 2^k`.  That fixes the number of stages of `popcount`
(`Impl/Popcount.lean`); the correctness of the stages themselves is not
proved (see `README.md`).
-/

import Flattening.Impl.Popcount
import Flattening.Proof.Basic

namespace Flattening

theorem addressBitsLoop_spec (size : Nat) : ∀ (fuel x r : Nat), x = 2 ^ r → 1 ≤ r →
    size ≤ x + fuel →
    size ≤ 2 ^ addressBitsLoop size fuel x r ∧ r ≤ addressBitsLoop size fuel x r ∧
      (addressBitsLoop size fuel x r = r ∨ 2 ^ (addressBitsLoop size fuel x r - 1) < size)
  | 0, x, r, hx, _, hs => by
    simp only [addressBitsLoop]
    exact ⟨by omega, Nat.le_refl _, Or.inl trivial⟩
  | fuel + 1, x, r, hx, hr, hs => by
    simp only [addressBitsLoop]
    by_cases h : x < size
    · rw [ite_pos' h]
      have hp : 0 < x := by rw [hx]; exact Nat.two_pow_pos r
      have := addressBitsLoop_spec size fuel (2 * x) (r + 1) (by rw [hx, Nat.pow_succ]; omega)
        (by omega) (by omega)
      refine ⟨this.1, by omega, ?_⟩
      rcases this.2.2 with h2 | h2
      · right; rw [h2]; simpa [← hx] using h
      · right; exact h2
    · rw [ite_neg' h]
      exact ⟨by rw [← hx]; omega, Nat.le_refl _, Or.inl rfl⟩

/-- `address_bits(size)` is the least `k >= 1` with `size <= 2^k`. -/
theorem addressBits_spec (size : Nat) :
    1 ≤ addressBits size ∧ size ≤ 2 ^ addressBits size ∧
      (2 ≤ addressBits size → 2 ^ (addressBits size - 1) < size) := by
  have := addressBitsLoop_spec size size 2 1 rfl (Nat.le_refl _) (by omega)
  unfold addressBits
  refine ⟨by omega, this.1, fun h2 => ?_⟩
  rcases this.2.2 with h3 | h3
  · omega
  · exact h3

end Flattening
