/-
Module: Comparing bit vectors from the top, and the compare-below chain

`lexLe`/`lexLt` compare two bit sequences from bit `k` down to bit `0`:
the first bit where they differ decides, and equal sequences compare as
`orEqual`.  `lex_val` says this is the comparison of the values.

`chain_sound` and `chain_ext` are the abstract content of the compact
encodings of `lt_or_le`: compare-below bits `cb i`, constrained only by
"if `cb i` and bit `i` differs, the result is that bit's comparison", "if
`cb i` and bit `i` agrees, then `cb (i-1)`", and the base case, force the
result to be the comparison whenever `cb k` holds (`chain_sound`); and a
choice of `cb` satisfying all of them exists (`chain_ext`).
-/

import Flattening.Proof.Negate

namespace Flattening

/-- Compare bits `k` down to `0`, from the top. -/
def lexCmp (A B : Nat → Bool) (orEqual : Bool) : Nat → Bool
  | 0 => if A 0 = B 0 then orEqual else (!A 0 && B 0)
  | k + 1 => if A (k + 1) = B (k + 1) then lexCmp A B orEqual k else (!A (k + 1) && B (k + 1))

/-- The value of bits `0` to `k`. -/
def valUpTo (A : Nat → Bool) : Nat → Nat
  | 0 => (A 0).toNat
  | k + 1 => valUpTo A k + 2 ^ (k + 1) * (A (k + 1)).toNat

theorem valUpTo_lt (A : Nat → Bool) : ∀ k, valUpTo A k < 2 ^ (k + 1)
  | 0 => by have := Bool.toNat_le_one (A 0); simp [valUpTo]; omega
  | k + 1 => by
    have ih := valUpTo_lt A k
    have := Bool.toNat_le_one (A (k + 1))
    simp only [valUpTo, Nat.pow_succ] at ih ⊢
    cases A (k + 1) <;> simp <;> omega

theorem lex_val (A B : Nat → Bool) (orEqual : Bool) : ∀ k,
    lexCmp A B orEqual k =
      if orEqual then decide (valUpTo A k ≤ valUpTo B k)
      else decide (valUpTo A k < valUpTo B k)
  | 0 => by
    simp only [lexCmp, valUpTo]
    rcases Bool.eq_false_or_eq_true (A 0) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (B 0) with h2 | h2 <;> cases orEqual <;> simp [h1, h2]
  | k + 1 => by
    have ih := lex_val A B orEqual k
    have ha := valUpTo_lt A k
    have hb := valUpTo_lt B k
    simp only [lexCmp, valUpTo]
    split
    · next h =>
      simp only [ih, h]
      cases orEqual <;> simp
    · next h =>
      rcases Bool.eq_false_or_eq_true (A (k + 1)) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (B (k + 1)) with h2 | h2 <;>
        simp only [h1, h2] at h ⊢ <;> cases orEqual <;> simp at h ⊢ <;> omega

/-- The bits of a list, as a function of the index. -/
def bitFn (bs : List Bool) (i : Nat) : Bool := bs.getD i false

theorem valUpTo_bitFn_take (bs : List Bool) : ∀ k,
    valUpTo (bitFn bs) k = val (bs.take (k + 1))
  | 0 => by
    cases bs with
    | nil => simp [valUpTo, bitFn]
    | cons b bs => simp [valUpTo, bitFn]
  | k + 1 => by
    rw [valUpTo, valUpTo_bitFn_take bs k, List.take_add_one (i := k + 1), val_append]
    by_cases h : k + 1 < bs.length
    · rw [List.getElem?_eq_getElem h, List.length_take, Nat.min_eq_left (by omega)]
      simp [bitFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    · rw [List.getElem?_eq_none (by omega)]
      simp [bitFn, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show bs.length ≤ k + 1 by omega)]

theorem valUpTo_bitFn (bs : List Bool) (hne : bs ≠ []) :
    valUpTo (bitFn bs) (bs.length - 1) = val bs := by
  rw [valUpTo_bitFn_take]
  have : bs.length - 1 + 1 = bs.length := by
    cases bs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  rw [this, List.take_length]

/-! ## The compare-below chain -/

/-- The constraints of the compact encodings, over bits. -/
structure ChainOk (A B cb : Nat → Bool) (r orEqual : Bool) (k : Nat) : Prop where
  res : ∀ i, i ≤ k → cb i = true → A i ≠ B i → r = (!A i && B i)
  chain : ∀ i, i < k → cb (i + 1) = true → A (i + 1) = B (i + 1) → cb i = true
  base : cb 0 = true → A 0 = B 0 → r = orEqual

theorem chain_sound {A B cb : Nat → Bool} {r orEqual : Bool} {k : Nat}
    (h : ChainOk A B cb r orEqual k) : ∀ i, i ≤ k → cb i = true → r = lexCmp A B orEqual i
  | 0, _, hc => by
    simp only [lexCmp]
    split
    · next he => exact h.base hc he
    · next he => exact h.res 0 (Nat.zero_le _) hc he
  | i + 1, hi, hc => by
    simp only [lexCmp]
    split
    · next he => exact chain_sound h i (by omega) (h.chain i (by omega) hc he)
    · next he => exact h.res (i + 1) hi hc he

/-- The choice of the compare-below bits: the bits above `i`, up to `k`,
agree. -/
def cbChoice (A B : Nat → Bool) (k : Nat) (i : Nat) : Bool :=
  if k ≤ i then true else (cbChoice A B k (i + 1) && (A (i + 1) == B (i + 1)))
termination_by k - i

theorem cbChoice_top (A B : Nat → Bool) (k : Nat) : cbChoice A B k k = true := by
  rw [cbChoice]; simp

theorem cbChoice_step {A B : Nat → Bool} {k i : Nat} (hi : i < k) :
    cbChoice A B k i = (cbChoice A B k (i + 1) && (A (i + 1) == B (i + 1))) := by
  rw [cbChoice]; simp [Nat.not_le.mpr hi]

theorem lexCmp_of_cb {A B : Nat → Bool} {orEqual : Bool} {k : Nat} :
    ∀ d i, i + d = k → cbChoice A B k i = true →
      lexCmp A B orEqual k = lexCmp A B orEqual i
  | 0, i, h, _ => by rw [← h]; rfl
  | d + 1, i, h, hc => by
    rw [cbChoice_step (by omega)] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [lexCmp_of_cb d (i + 1) (by omega) hc.1]
    simp [lexCmp, hc.2]

theorem chain_ext (A B : Nat → Bool) (orEqual : Bool) (k : Nat) :
    ChainOk A B (cbChoice A B k) (lexCmp A B orEqual k) orEqual k where
  res := by
    intro i hi hc hne
    rw [lexCmp_of_cb (k - i) i (by omega) hc]
    cases i with
    | zero => simp [lexCmp, hne]
    | succ i => simp [lexCmp, hne]
  chain := by
    intro i hi hc he
    rw [cbChoice_step hi, hc, he]; simp
  base := by
    intro hc he
    rw [lexCmp_of_cb k 0 (by omega) hc]
    simp [lexCmp, he]

end Flattening
