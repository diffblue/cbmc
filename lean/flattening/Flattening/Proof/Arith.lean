/-
Module: Values of bit lists

The arithmetic facts the circuit proofs reduce to: how `val` and `sval`
behave under the list operations `bv_utils.cpp` uses (append, take, drop,
the last bit, inversion), and the sign bit as a range test.
-/

import Flattening.Proof.Basic
import Flattening.Impl.Static

namespace Flattening

theorem Bool.toNat_xor3 (x y z : Bool) :
    (xor (xor x y) z).toNat + 2 * (maj x y z).toNat = x.toNat + y.toNat + z.toNat := by
  cases x <;> cases y <;> cases z <;> decide

theorem pow_succ_mul (n k : Nat) : 2 ^ (n + 1) * k = 2 * (2 ^ n * k) := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]

theorem two_pow_pos (n : Nat) : 0 < 2 ^ n := Nat.two_pow_pos n

/-! ## Inversion -/

@[simp] theorem length_inverted (b : Bv) : (inverted b).length = b.length := by
  simp [inverted]

theorem bits_inverted (σ : Asg) (b : Bv) : bits σ (inverted b) = (bits σ b).map (!·) := by
  simp [bits, inverted]

theorem toNat_inverted (σ : Asg) (b : Bv) :
    toNat σ (inverted b) + toNat σ b + 1 = 2 ^ b.length := by
  induction b with
  | nil => rfl
  | cons l b ih =>
    simp only [inverted, List.map_cons, toNat_cons, Lit.eval_not, List.length_cons,
      Nat.pow_succ] at ih ⊢
    cases l.eval σ <;> simp <;> omega

theorem below_inverted {n : Nat} {b : Bv} (h : HasBelow.below n b) :
    HasBelow.below n (inverted b) := by
  intro l hl
  simp only [inverted, List.mem_map] at hl
  obtain ⟨l', hl', rfl⟩ := hl
  exact Lit.below_not.mpr (h l' hl')

/-! ## The last bit -/

theorem msb_concat (bs : List Bool) (b : Bool) : msb (bs ++ [b]) = b := by
  simp [msb]

theorem val_concat (bs : List Bool) (b : Bool) :
    val (bs ++ [b]) = val bs + 2 ^ bs.length * b.toNat := by
  rw [val_append]; simp

/-- The sign bit is set iff the unsigned value is at least `2^(n-1)`. -/
theorem msb_iff (bs : List Bool) (b : Bool) :
    b = true ↔ 2 ^ bs.length ≤ val (bs ++ [b]) := by
  rw [val_concat]
  have := val_lt bs
  cases b <;> simp <;> omega

theorem sval_concat (bs : List Bool) (b : Bool) :
    sval (bs ++ [b]) = (val bs : Int) - if b then (2 : Int) ^ bs.length else 0 := by
  simp only [sval, msb_concat, val_concat, List.length_append, List.length_singleton]
  cases b <;> simp [Int.pow_succ] <;> omega

theorem eq_nil_or_concat' {α : Type} (l : List α) : l = [] ∨ ∃ L b, l = L ++ [b] := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    right
    rcases ih with h | ⟨L, b, h⟩
    · exact ⟨[], x, by simp [h]⟩
    · exact ⟨x :: L, b, by simp [h]⟩

theorem sval_emod (bs : List Bool) : sval bs % (2 : Int) ^ bs.length = val bs := by
  have hlt := val_lt bs
  have hpos : (0 : Int) < 2 ^ bs.length := by exact_mod_cast two_pow_pos bs.length
  unfold sval
  split
  · rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)
  · rw [Int.sub_zero]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)

theorem toInt_emod (σ : Asg) (bv : Bv) : toInt σ bv % (2 : Int) ^ bv.length = toNat σ bv := by
  have := sval_emod (bits σ bv); simpa [toInt, toNat] using this

/-- The range of two's-complement values. -/
theorem sval_range (bs : List Bool) (b : Bool) :
    -(2 : Int) ^ bs.length ≤ sval (bs ++ [b]) ∧ sval (bs ++ [b]) < (2 : Int) ^ bs.length := by
  rw [sval_concat]
  have hlt := val_lt bs
  have hlt' : (val bs : Int) < 2 ^ bs.length := by exact_mod_cast hlt
  cases b <;> simp <;> omega

/-- The sign bit is set iff the value is negative. -/
theorem msb_iff_neg (bs : List Bool) (b : Bool) : b = true ↔ sval (bs ++ [b]) < 0 := by
  rw [sval_concat]
  have hlt' : (val bs : Int) < 2 ^ bs.length := by exact_mod_cast val_lt bs
  cases b <;> simp <;> omega

/-- `sval` is determined by its residue and its range. -/
theorem sval_unique {bs : List Bool} {b : Bool} {x : Int}
    (hm : x % (2 : Int) ^ (bs.length + 1) = val (bs ++ [b]))
    (hlo : -(2 : Int) ^ bs.length ≤ x) (hhi : x < (2 : Int) ^ bs.length) :
    sval (bs ++ [b]) = x := by
  have hmod := sval_emod (bs ++ [b])
  simp only [List.length_append, List.length_singleton] at hmod
  have hr := sval_range bs b
  have hp : (2 : Int) ^ (bs.length + 1) = 2 * 2 ^ bs.length := by rw [Int.pow_succ]; omega
  rw [← hm] at hmod
  -- two values in a window of width 2^(n+1) with the same residue are equal
  generalize sval (bs ++ [b]) = y at hmod hr ⊢
  generalize hM : (2 : Int) ^ (bs.length + 1) = M at hmod hp
  generalize (2 : Int) ^ bs.length = h at hp hr hlo hhi
  have e1 : (y + h) % M = y + h := Int.emod_eq_of_lt (by omega) (by omega)
  have e2 : (x + h) % M = x + h := Int.emod_eq_of_lt (by omega) (by omega)
  have e3 : (y + h) % M = (x + h) % M := by rw [Int.add_emod, hmod, ← Int.add_emod]
  omega

/-- Signed comparison: the sign bits decide if they differ, the low bits
otherwise. -/
theorem sval_lt_iff (L M : List Bool) (p q : Bool) (hl : L.length = M.length) :
    sval (L ++ [p]) < sval (M ++ [q]) ↔ (p = true ∧ q = false) ∨ (p = q ∧ val L < val M) := by
  rw [sval_concat, sval_concat, ← hl]
  have h1 : (val L : Int) < 2 ^ L.length := by exact_mod_cast val_lt L
  have h2 : (val M : Int) < 2 ^ L.length := by rw [hl]; exact_mod_cast val_lt M
  cases p <;> cases q <;> simp <;> omega

theorem sval_le_iff (L M : List Bool) (p q : Bool) (hl : L.length = M.length) :
    sval (L ++ [p]) ≤ sval (M ++ [q]) ↔ (p = true ∧ q = false) ∨ (p = q ∧ val L ≤ val M) := by
  rw [sval_concat, sval_concat, ← hl]
  have h1 : (val L : Int) < 2 ^ L.length := by exact_mod_cast val_lt L
  have h2 : (val M : Int) < 2 ^ L.length := by rw [hl]; exact_mod_cast val_lt M
  cases p <;> cases q <;> simp <;> omega

/-! ## Constants -/

theorem val_natBits (w n : Nat) : val (natBits w n) = n % 2 ^ w := by
  induction w generalizing n with
  | zero => simp [natBits, Nat.mod_one]
  | succ w ih =>
    simp only [natBits, val_cons, ih, Nat.pow_succ]
    rw [Nat.mul_comm (2 ^ w) 2, Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

theorem length_natBits (w n : Nat) : (natBits w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [natBits, ih]

end Flattening
