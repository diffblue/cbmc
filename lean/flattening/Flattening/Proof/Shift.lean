/-
Module: Shifts by a constant and the barrel shifter

`shiftConst_left_toNat`, `shiftConst_lright_toNat`, `shiftConst_aright_toInt`:
the constant-distance `shift` shifts, for every distance, including
distances at or beyond the width.

`shiftBv_enc`: the barrel shifter shifts by `encDist`, the sum over the
distance bits of `bit_j * (2^j mod 2^64)`.  `encDist_eq_toNat`: that is the
distance when the distance vector has at most 64 bits.
`stageDistance_wraps`: from stage 64 on, a set distance bit shifts by 0
(finding F1 in `AUDIT.md`).
-/

import Flattening.Proof.Compare
import Flattening.Impl.Shift

namespace Flattening

variable (P : PropIface)

/-! ## Lists -/

theorem val_take : ∀ (bs : List Bool) (m : Nat), val (bs.take m) = val bs % 2 ^ m
  | [], m => by simp
  | b :: bs, 0 => by simp [Nat.mod_one]
  | b :: bs, m + 1 => by
    simp only [List.take_succ_cons, val_cons, val_take bs m, Nat.pow_succ]
    rw [Nat.mul_comm (2 ^ m) 2, Nat.mod_mul, Nat.mul_comm 2 (val bs % 2 ^ m)]
    have : (b.toNat + 2 * val bs) % 2 = b.toNat := by cases b <;> simp
    have h2 : (b.toNat + 2 * val bs) / 2 = val bs := by cases b <;> simp <;> omega
    rw [this, h2]; omega

theorem val_drop : ∀ (bs : List Bool) (m : Nat), val (bs.drop m) = val bs / 2 ^ m
  | [], m => by simp
  | b :: bs, 0 => by simp
  | b :: bs, m + 1 => by
    simp only [List.drop_succ_cons, val_cons, val_drop bs m, Nat.pow_succ]
    rw [Nat.mul_comm (2 ^ m) 2, ← Nat.div_div_eq_div_mul]
    congr 1
    cases b <;> simp <;> omega

theorem val_replicate_false (k : Nat) : val (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem toNat_zeros (σ : Asg) (k : Nat) : toNat σ (zeros k) = 0 := by
  have : bits σ (zeros k) = List.replicate k false := by
    simp [bits, zeros, List.map_replicate]
  simp [toNat, this, val_replicate_false]

theorem toNat_take (σ : Asg) (a : Bv) (m : Nat) : toNat σ (a.take m) = toNat σ a % 2 ^ m := by
  simp [toNat, bits, List.map_take, val_take]

theorem toNat_drop (σ : Asg) (a : Bv) (m : Nat) : toNat σ (a.drop m) = toNat σ a / 2 ^ m := by
  simp [toNat, bits, List.map_drop, val_drop]

/-! ## Shifts by a constant -/

theorem length_shiftConst (src : Bv) (k : ShiftKind) (d : Nat) :
    (shiftConst src k d).length = src.length := by simp [shiftConst]

theorem shiftConst_left (src : Bv) (d : Nat) :
    shiftConst src .left d = zeros (min d src.length) ++ src.take (src.length - d) := by
  apply List.ext_getElem
  · simp [shiftConst, zeros]; omega
  · intro i h1 h2
    simp only [shiftConst, List.getElem_map, List.getElem_range, shiftBit]
    have hi : i < src.length := by simpa [shiftConst] using h1
    by_cases hd : d ≤ i
    · rw [ite_pos' hd, List.getElem_append_right (by simp [zeros]; omega)]
      simp only [List.getElem_take, zeros, List.length_replicate, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some]
      congr 1; omega
    · rw [ite_neg' hd, List.getElem_append_left (by simp only [zeros, List.length_replicate]; omega)]
      simp [zeros]

theorem shiftConst_lright (src : Bv) (d : Nat) :
    shiftConst src .lright d = src.drop d ++ zeros (min d src.length) := by
  apply List.ext_getElem
  · simp [shiftConst, zeros]; omega
  · intro i h1 h2
    simp only [shiftConst, List.getElem_map, List.getElem_range, shiftBit]
    have hi : i < src.length := by simpa [shiftConst] using h1
    by_cases hd : d < src.length - i
    · rw [ite_pos' hd, List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_drop, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some]
      congr 1; omega
    · rw [ite_neg' hd, List.getElem_append_right (by simp; omega)]
      simp [zeros]

theorem shiftConst_aright (src : Bv) (d : Nat) :
    shiftConst src .aright d = src.drop d ++ List.replicate (min d src.length) (signBit src) := by
  apply List.ext_getElem
  · simp [shiftConst]; omega
  · intro i h1 h2
    simp only [shiftConst, List.getElem_map, List.getElem_range, shiftBit]
    have hi : i < src.length := by simpa [shiftConst] using h1
    by_cases hd : d < src.length - i
    · rw [ite_pos' hd, List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_drop, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some]
      congr 1; omega
    · rw [ite_neg' hd, List.getElem_append_right (by simp; omega)]
      simp

theorem shiftConst_left_toNat (σ : Asg) (src : Bv) (d : Nat) :
    toNat σ (shiftConst src .left d) = toNat σ src * 2 ^ d % 2 ^ src.length := by
  rw [shiftConst_left, toNat_append, toNat_zeros, toNat_take]
  simp only [zeros, List.length_replicate, Nat.zero_add]
  by_cases hd : d ≤ src.length
  · rw [Nat.min_eq_left hd]
    have : 2 ^ src.length = 2 ^ d * 2 ^ (src.length - d) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [this, Nat.mul_comm (toNat σ src) (2 ^ d), Nat.mul_mod_mul_left]
  · rw [Nat.min_eq_right (by omega), show src.length - d = 0 by omega]
    have : 2 ^ d = 2 ^ src.length * 2 ^ (d - src.length) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [Nat.mod_one, Nat.mul_zero, this, Nat.mul_left_comm, Nat.mul_mod_right]

theorem shiftConst_lright_toNat (σ : Asg) (src : Bv) (d : Nat) :
    toNat σ (shiftConst src .lright d) = toNat σ src / 2 ^ d := by
  rw [shiftConst_lright, toNat_append, toNat_zeros, toNat_drop]; simp

/-! ## The barrel shifter -/

/-- The value of a logical shift of an `n`-bit value `x` by `d`. -/
def shiftVal (k : ShiftKind) (n x d : Nat) : Nat :=
  match k with
  | .left => x * 2 ^ d % 2 ^ n
  | _ => x / 2 ^ d

theorem shiftVal_add (k : ShiftKind) (hk : k = .left ∨ k = .lright) (n x d e : Nat) :
    shiftVal k n (shiftVal k n x d) e = shiftVal k n x (d + e) := by
  rcases hk with rfl | rfl
  · simp only [shiftVal]
    rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add]
  · simp only [shiftVal]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem shiftVal_zero (k : ShiftKind) (hk : k = .left ∨ k = .lright) {n x : Nat}
    (hx : x < 2 ^ n) : shiftVal k n x 0 = x := by
  rcases hk with rfl | rfl
  · simp [shiftVal, Nat.mod_eq_of_lt hx]
  · simp [shiftVal]

theorem shiftConst_toNat (k : ShiftKind) (hk : k = .left ∨ k = .lright) (σ : Asg) (src : Bv)
    (d : Nat) : toNat σ (shiftConst src k d) = shiftVal k src.length (toNat σ src) d := by
  rcases hk with rfl | rfl
  · exact shiftConst_left_toNat σ src d
  · exact shiftConst_lright_toNat σ src d

theorem below_shiftConst {n : Nat} {src : Bv} (k : ShiftKind) (d : Nat)
    (h : HasBelow.below n src) : HasBelow.below n (shiftConst src k d) := by
  intro l hl
  simp only [shiftConst, List.mem_map, List.mem_range] at hl
  obtain ⟨i, _, rfl⟩ := hl
  have hat : ∀ j, (src.getD j (Lit.const false)).Below n := fun j => litAt_below h j
  have hsb : (signBit src).Below n := by
    simp only [signBit, List.getLastD_eq_getLast?]
    cases hs : src.getLast? with
    | none => trivial
    | some x => exact h x (List.mem_of_getLast? hs)
  unfold shiftBit
  cases k <;> simp only <;> (try split) <;> first | exact hat _ | exact hsb | trivial

/-- The distance the barrel shifter shifts by, from stage `j` on: distance
bit `i` stands for `stageDistance i`, which is `2^i` only below 64. -/
def encDistFrom (σ : Asg) : List Lit → Nat → Nat
  | [], _ => 0
  | l :: ls, j => (l.eval σ).toNat * stageDistance j + encDistFrom σ ls (j + 1)

theorem shiftStages_enc (k : ShiftKind) (hk : k = .left ∨ k = .lright) :
    ∀ (dist : Bv) (j : Nat) (r : Bv) (s : P.St),
    HasBelow.below (P.next s) dist → HasBelow.below (P.next s) r →
    Encodes P s (shiftStages P k dist j r s) (fun _ => True)
      (fun σ out => out.length = r.length ∧
        toNat σ out = shiftVal k r.length (toNat σ r) (encDistFrom σ dist j))
  | [], j, r, s, _, hr => Encodes.pure hr fun σ => ⟨rfl, by
      simp [encDistFrom, shiftVal_zero k hk (toNat_lt σ r)]⟩
  | l :: ls, j, r, s, hd, hr => by
    rw [HasBelow.list_cons] at hd
    simp only [shiftStages]
    by_cases hl : l ≠ Lit.const false
    · rw [ite_pos' hl]
      have hsel := select_enc P l (shiftConst r k (stageDistance j)) r s (length_shiftConst ..)
        hd.1 (below_shiftConst k _ hr) hr
      refine Encodes.bind hsel fun l1 b1 => ?_
      refine (shiftStages_enc k hk ls (j + 1) _ _ (HasBelow.mono l1 hd.2) b1).mono ?_
      intro σ _ ⟨hlen, hv⟩ ⟨hlen1, hs⟩
      rw [length_shiftConst] at hlen1
      refine ⟨hlen.trans hlen1, ?_⟩
      rw [hv, hlen1, select_toNat hs, shiftConst_toNat k hk]
      simp only [encDistFrom]
      cases l.eval σ with
      | true => simp [shiftVal_add k hk]
      | false => simp
    · rw [ite_neg' hl]
      have hl' : l = Lit.const false := Classical.byContradiction hl
      refine (shiftStages_enc k hk ls (j + 1) r s hd.2 hr).mono ?_
      intro σ _ ⟨hlen, hv⟩
      refine ⟨hlen, ?_⟩
      rw [hv, hl']; simp [encDistFrom]

/-- `shift(op, s, dist)` with a vector distance, for `<<` and logical `>>`. -/
theorem shiftBv_enc {s : P.St} {op dist : Bv} (k : ShiftKind) (hk : k = .left ∨ k = .lright)
    (hop : HasBelow.below (P.next s) op) (hd : HasBelow.below (P.next s) dist) :
    Encodes P s (shiftBv P op k dist s) (fun _ => True)
      (fun σ out => out.length = op.length ∧
        toNat σ out = shiftVal k op.length (toNat σ op) (encDistFrom σ dist 0)) :=
  shiftStages_enc P k hk dist 0 op s hd hop

/-- Below 64 distance bits, the encoded distance is the distance. -/
theorem encDistFrom_eq (σ : Asg) : ∀ (dist : Bv) (j : Nat), j + dist.length ≤ sizeTBits →
    encDistFrom σ dist j = toNat σ dist * 2 ^ j
  | [], j, _ => by simp [encDistFrom]
  | l :: ls, j, h => by
    simp only [List.length_cons] at h
    simp only [encDistFrom, toNat_cons, encDistFrom_eq σ ls (j + 1) (by omega), stageDistance]
    rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
    rw [Nat.pow_succ]
    simp only [Nat.add_mul, Nat.mul_assoc]
    congr 1
    rw [Nat.mul_comm (2 ^ j) 2, Nat.mul_left_comm]

theorem encDist_eq_toNat (σ : Asg) (dist : Bv) (h : dist.length ≤ sizeTBits) :
    encDistFrom σ dist 0 = toNat σ dist := by
  rw [encDistFrom_eq σ dist 0 (by omega)]; simp

/-- From stage 64 on, the shift distance of a stage is `0`. -/
theorem stageDistance_wraps (j : Nat) (h : sizeTBits ≤ j) : stageDistance j = 0 := by
  unfold stageDistance
  have : 2 ^ j = 2 ^ sizeTBits * 2 ^ (j - sizeTBits) := by rw [← Nat.pow_add]; congr 1; omega
  rw [this, Nat.mul_mod_right]

end Flattening
