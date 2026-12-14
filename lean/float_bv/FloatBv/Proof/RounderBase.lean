/-
Module: arithmetic facts about `BV` used by the rounder proofs

The signed reading of a pattern (`toInt`), the operators of `ExprSem` on
patterns of `k + 1` bits as arithmetic on integers, and `address_bits`.
-/

import FloatBv.Impl.Rounder
import FloatBv.Proof.Unpack
import FloatBv.Proof.ToInteger
import Flattening.Proof.Basic

namespace FloatBv

open Flattening Floatbv

/-- `toInt` is in the range of a `k + 1` bit signed number. -/
theorem toInt_range (k : Nat) (a : BV) (hw : a.w = k + 1) (wf : a.Wf) :
    -(2 ^ k : Int) ≤ a.toInt ∧ a.toInt < 2 ^ k := by
  obtain ⟨w, v⟩ := a
  simp only [] at hw
  subst hw
  unfold BV.Wf at wf
  simp only [] at wf
  rw [toInt_mk]
  have hP : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ']
  have hI : (2 : Int) ^ (k + 1) = 2 * ((2 ^ k : Nat) : Int) := by
    push_cast; rw [Int.pow_succ]; omega
  rw [hI]
  simp only [hP] at wf
  have : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by push_cast; rfl
  rw [this]
  generalize 2 ^ k = H at *
  by_cases h : H ≤ v <;> simp [h] <;> omega

/-- A pattern whose value is congruent to `y` modulo `2^w`, and `y` in the signed
range, has `toInt = y`. -/
theorem toInt_of_emod (k : Nat) (x : BV) (hw : x.w = k + 1) (wf : x.Wf) (y : Int)
    (hlo : -(2 ^ k : Int) ≤ y) (hhi : y < 2 ^ k)
    (h : (x.v : Int) % ((2 ^ (k + 1) : Nat) : Int) = y % ((2 ^ (k + 1) : Nat) : Int)) :
    x.toInt = y := by
  obtain ⟨w, v⟩ := x
  simp only [] at hw h
  subst hw
  unfold BV.Wf at wf
  simp only [] at wf
  rw [toInt_mk]
  have hP : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ']
  have hI : (2 : Int) ^ (k + 1) = 2 * ((2 ^ k : Nat) : Int) := by
    push_cast; rw [Int.pow_succ]; omega
  have hI' : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by push_cast; rfl
  rw [hI]
  have hc : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
    rw [hP]; push_cast; rfl
  rw [hc] at h
  rw [hP] at wf
  rw [hI'] at hlo hhi
  have hpos := Nat.two_pow_pos k
  generalize 2 ^ k = H at *
  have hv : (v : Int) % (2 * (H : Int)) = v := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hv] at h
  rcases Int.lt_or_le y 0 with hy | hy
  · have e1 : y % (2 * (H : Int)) = y + 2 * H := by
      rw [← Int.add_emod_right y (2 * H)]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [e1] at h
    have : H ≤ v := by omega
    simp only [this, ite_true]; omega
  · have e1 : y % (2 * (H : Int)) = y := Int.emod_eq_of_lt hy (by omega)
    rw [e1] at h
    have : ¬ H ≤ v := by omega
    simp only [this, ite_false]; omega

/-- Every `x` is congruent to its `toInt`. -/
theorem toInt_emod (a : BV) :
    (a.toInt) % ((2 ^ a.w : Nat) : Int) = (a.v : Int) % ((2 ^ a.w : Nat) : Int) := by
  unfold BV.toInt
  by_cases h : a.isNeg = true
  · simp only [h, ite_true]
    have : ((2 ^ a.w : Nat) : Int) = 2 ^ a.w := by push_cast; rfl
    rw [this, Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
  · simp [h]

theorem sub_emod (a b : BV) (hb : b.v < 2 ^ a.w) :
    ((a.sub b).v : Int) % ((2 ^ a.w : Nat) : Int) =
      ((a.v : Int) - b.v) % ((2 ^ a.w : Nat) : Int) := by
  unfold BV.sub
  simp only []
  rw [Nat.mod_eq_of_lt hb]
  have hle : b.v ≤ 2 ^ a.w := Nat.le_of_lt hb
  rw [Int.natCast_emod]
  have : ((a.v + (2 ^ a.w - b.v) : Nat) : Int) = ((a.v : Int) - b.v) + ((2 ^ a.w : Nat) : Int) := by
    omega
  rw [this, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
  exact Int.add_emod_right _ _

theorem add_emod (a b : BV) :
    ((a.add b).v : Int) % ((2 ^ a.w : Nat) : Int) =
      ((a.v : Int) + b.v) % ((2 ^ a.w : Nat) : Int) := by
  unfold BV.add
  simp only []
  rw [Int.natCast_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
  congr 1

theorem toInt_sub (k : Nat) (a b : BV) (hw : a.w = k + 1) (hb : b.v < 2 ^ a.w) (y : Int)
    (hy : y = a.toInt - b.v) (hlo : -(2 ^ k : Int) ≤ y) (hhi : y < 2 ^ k) :
    (a.sub b).toInt = y ∧ (a.sub b).w = a.w := by
  refine ⟨?_, rfl⟩
  refine toInt_of_emod k (a.sub b) hw (Nat.mod_lt _ (Nat.two_pow_pos _)) y hlo hhi ?_
  have h1 := sub_emod a b hb
  rw [hw] at h1
  show ((a.sub b).v : Int) % _ = _
  rw [h1, hy]
  have h2 := toInt_emod a
  rw [hw] at h2
  rw [Int.sub_emod, ← h2, ← Int.sub_emod]

theorem toInt_add (k : Nat) (a b : BV) (hw : a.w = k + 1) (y : Int)
    (hy : y = a.toInt + b.toInt) (hbw : b.w = a.w) (hlo : -(2 ^ k : Int) ≤ y) (hhi : y < 2 ^ k) :
    (a.add b).toInt = y ∧ (a.add b).w = a.w := by
  refine ⟨?_, rfl⟩
  refine toInt_of_emod k (a.add b) hw (Nat.mod_lt _ (Nat.two_pow_pos _)) y hlo hhi ?_
  have h1 := add_emod a b
  rw [hw] at h1
  show ((a.add b).v : Int) % _ = _
  rw [h1, hy]
  have h2 := toInt_emod a
  have h3 := toInt_emod b
  rw [hw] at h2
  rw [hbw, hw] at h3
  rw [Int.add_emod, ← h2, ← h3, ← Int.add_emod]

theorem toInt_sub' (k : Nat) (a b : BV) (hw : a.w = k + 1) (y : Int)
    (hy : y = a.toInt - b.toInt) (hbw : b.w = a.w) (hb : b.Wf) (hlo : -(2 ^ k : Int) ≤ y)
    (hhi : y < 2 ^ k) :
    (a.sub b).toInt = y ∧ (a.sub b).w = a.w := by
  refine ⟨?_, rfl⟩
  refine toInt_of_emod k (a.sub b) hw (Nat.mod_lt _ (Nat.two_pow_pos _)) y hlo hhi ?_
  have h1 := sub_emod a b (by rw [← hbw]; exact hb)
  rw [hw] at h1
  show ((a.sub b).v : Int) % _ = _
  rw [h1, hy]
  have h2 := toInt_emod a
  have h3 := toInt_emod b
  rw [hw] at h2
  rw [hbw, hw] at h3
  rw [Int.sub_emod, ← h2, ← h3, ← Int.sub_emod]

/-- Sign extension (`typecast_exprt` from a signed type to a wider type) keeps the
signed value. -/
theorem resize_toInt (a : BV) (w' : Nat) (h1 : 1 ≤ a.w) (h2 : a.w ≤ w') (wf : a.Wf) :
    (a.resize true w').toInt = a.toInt ∧ (a.resize true w').w = w' ∧ (a.resize true w').Wf := by
  obtain ⟨k0, hk0⟩ : ∃ k0, a.w = k0 + 1 := ⟨a.w - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, w' = k + 1 := ⟨w' - 1, by omega⟩
  have hrange := toInt_range k0 a hk0 wf
  have hpk : 2 ^ k0 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  have hI : ((2 ^ k : Nat) : Int) = 2 ^ k := by push_cast; rfl
  have hI0 : ((2 ^ k0 : Nat) : Int) = 2 ^ k0 := by push_cast; rfl
  have hwf : a.v < 2 ^ a.w := wf
  rcases Nat.eq_or_lt_of_le h2 with heq | hlt
  · have : a.resize true w' = a := by
      obtain ⟨aw, av⟩ := a
      simp only [] at heq hwf
      subst heq
      simp only [BV.resize, Nat.le_refl, ite_true, Nat.mod_eq_of_lt hwf]
    rw [this]
    exact ⟨rfl, heq, wf⟩
  · have hnle : ¬ w' ≤ a.w := by omega
    have hpw : 2 ^ a.w ≤ 2 ^ w' := Nat.pow_le_pow_right (by decide) h2
    have hMw : ((2 ^ (k + 1) : Nat) : Int) = ((2 ^ w' : Nat) : Int) := by rw [hk]
    by_cases hn : a.isNeg = true
    · have hv : a.resize true w' = ⟨w', a.v + 2 ^ w' - 2 ^ a.w⟩ := by
        unfold BV.resize; simp [hnle, hn]
      have ht : a.toInt = (a.v : Int) - ((2 ^ a.w : Nat) : Int) := by
        unfold BV.toInt; simp [hn]
      have hwf2 : (BV.mk w' (a.v + 2 ^ w' - 2 ^ a.w)).Wf := by
        unfold BV.Wf; simp only []; omega
      rw [hv]
      refine ⟨?_, rfl, hwf2⟩
      refine toInt_of_emod k _ (by simp [hk]) hwf2 a.toInt ?_ ?_ ?_
      · have := hrange.1; rw [← hI0] at this; rw [← hI]; omega
      · have := hrange.2; rw [← hI0] at this; rw [← hI]; omega
      · simp only []
        rw [hMw, hk, ht]
        have : ((a.v + 2 ^ (k + 1) - 2 ^ a.w : Nat) : Int) =
            ((a.v : Int) - ((2 ^ a.w : Nat) : Int)) + ((2 ^ (k + 1) : Nat) : Int) := by
          have hpw' : 2 ^ a.w ≤ 2 ^ (k + 1) := by rw [← hk]; exact hpw
          omega
        rw [this]
        exact Int.add_emod_right _ _
    · have hv : a.resize true w' = ⟨w', a.v⟩ := by
        unfold BV.resize; simp [hnle, hn]
      have ht : a.toInt = (a.v : Int) := by
        unfold BV.toInt; simp [hn]
      have hwf2 : (BV.mk w' a.v).Wf := by
        unfold BV.Wf; simp only []; omega
      rw [hv]
      refine ⟨?_, rfl, hwf2⟩
      refine toInt_of_emod k _ (by simp [hk]) hwf2 a.toInt ?_ ?_ ?_
      · have := hrange.1; rw [← hI0] at this; rw [← hI]; omega
      · have := hrange.2; rw [← hI0] at this; rw [← hI]; omega
      · simp only []
        rw [ht]

end FloatBv
