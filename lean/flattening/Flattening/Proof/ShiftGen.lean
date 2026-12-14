/-
Module: The barrel shifter for the arithmetic shift and the rotations

`shiftBv_enc` (`Proof/Shift.lean`) covers `<<` and logical `>>`.  Here the
same stage-by-stage induction is run once for any relation `BRel` between the
input bits, the output bits and a distance that is the identity at `0`, is
the constant-distance `shift` at `d`, and composes (`shiftStages_rel`), and
then instantiated for `SHIFT_ARIGHT` (`shiftBv_aright_enc`: the value is
divided by `2^D`, rounding down) and for the rotations (`shiftBv_rotl_enc`,
`shiftBv_rotr_enc`).  `D` is `encDistFrom`, so the 64-stage wrap of
`stageDistance` (finding F1) is kept.
-/

import Flattening.Proof.Shift
import Flattening.Proof.Static

namespace Flattening

variable (P : PropIface)

/-! ## The generic stage induction -/

theorem shiftStages_rel (k : ShiftKind) (BRel : List Bool → List Bool → Nat → Prop)
    (hz : ∀ xs, BRel xs xs 0)
    (hc : ∀ σ r d, BRel (bits σ r) (bits σ (shiftConst r k d)) d)
    (ht : ∀ xs ys zs d e, BRel xs ys d → BRel ys zs e → BRel xs zs (d + e)) :
    ∀ (dist : Bv) (j : Nat) (r : Bv) (s : P.St),
    HasBelow.below (P.next s) dist → HasBelow.below (P.next s) r →
    Encodes P s (shiftStages P k dist j r s) (fun _ => True)
      (fun σ out => out.length = r.length ∧
        BRel (bits σ r) (bits σ out) (encDistFrom σ dist j))
  | [], j, r, s, _, hr => Encodes.pure hr fun σ => ⟨rfl, by
      simpa [encDistFrom] using hz (bits σ r)⟩
  | l :: ls, j, r, s, hd, hr => by
    rw [HasBelow.list_cons] at hd
    simp only [shiftStages]
    by_cases hl : l ≠ Lit.const false
    · rw [ite_pos' hl]
      have hsel := select_enc P l (shiftConst r k (stageDistance j)) r s (length_shiftConst ..)
        hd.1 (below_shiftConst k _ hr) hr
      refine Encodes.bind hsel fun l1 b1 => ?_
      refine (shiftStages_rel k BRel hz hc ht ls (j + 1) _ _ (HasBelow.mono l1 hd.2) b1).mono ?_
      intro σ _ ⟨hlen, hv⟩ ⟨hlen1, hs⟩
      rw [length_shiftConst] at hlen1
      refine ⟨hlen.trans hlen1, ?_⟩
      simp only [encDistFrom]
      cases hb : l.eval σ with
      | true =>
        rw [hb] at hs
        simp only [↓reduceIte] at hs
        rw [hs] at hv
        have := ht _ _ _ _ _ (hc σ r (stageDistance j)) hv
        simpa using this
      | false =>
        rw [hb] at hs
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        rw [hs] at hv
        simpa using hv
    · rw [ite_neg' hl]
      have hl' : l = Lit.const false := Classical.byContradiction hl
      refine (shiftStages_rel k BRel hz hc ht ls (j + 1) r s hd.2 hr).mono ?_
      intro σ _ ⟨hlen, hv⟩
      refine ⟨hlen, ?_⟩
      rw [hl']; simpa [encDistFrom] using hv

/-! ## Arithmetic right shift -/

theorem eval_signBit (σ : Asg) (src : Bv) : (signBit src).eval σ = msb (bits σ src) := by
  rcases eq_nil_or_concat' src with rfl | ⟨L, m, rfl⟩
  · simp [signBit, msb, bits]
  · rw [signBit_concat]; simp [bits, msb]

theorem bits_shiftConst_aright (σ : Asg) (src : Bv) (d : Nat) :
    bits σ (shiftConst src .aright d) =
      (bits σ src).drop d ++ List.replicate (min d src.length) (msb (bits σ src)) := by
  rw [shiftConst_aright]
  simp [bits, List.map_drop, List.map_replicate, eval_signBit]

theorem msb_aright (bs : List Bool) (d : Nat) (h : bs ≠ []) :
    msb (bs.drop d ++ List.replicate (min d bs.length) (msb bs)) = msb bs := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hk : 0 < min d bs.length := by
      have : 0 < bs.length := List.length_pos_iff.mpr h
      omega
    obtain ⟨k, hk'⟩ : ∃ k, min d bs.length = k + 1 := ⟨min d bs.length - 1, by omega⟩
    rw [hk', List.replicate_succ']
    rw [← List.append_assoc, msb_concat]

theorem sval_aright_core (bs : List Bool) (d : Nat) (hne : bs ≠ []) :
    sval (bs.drop d ++ List.replicate (min d bs.length) (msb bs)) = sval bs / 2 ^ d := by
  have hn : 0 < bs.length := List.length_pos_iff.mpr hne
  have hR : (bs.drop d ++ List.replicate (min d bs.length) (msb bs)).length = bs.length := by
    simp; omega
  have hV := val_lt bs
  have hdrop := val_drop bs d
  have happ := val_append (bs.drop d) (List.replicate (min d bs.length) (msb bs))
  simp only [List.length_drop] at happ
  have hmsb := msb_aright bs d hne
  have hpd : 0 < 2 ^ d := Nat.two_pow_pos d
  have hpdI : (0 : Int) < 2 ^ d := by exact_mod_cast hpd
  unfold sval
  rw [hmsb, hR, happ, hdrop]
  generalize hb : msb bs = b
  generalize hV' : val bs = V at *
  generalize bs.length = n at *
  cases b with
  | false =>
    simp [val_replicate_false]
  | true =>
    simp only [ite_true]
    rw [hb] at happ
    have hW := val_replicate_true (min d n)
    generalize val (List.replicate (min d n) true) = W at *
    by_cases hdn : d ≤ n
    · have hk : min d n = d := Nat.min_eq_left hdn
      rw [hk] at hW
      have h2n : 2 ^ n = 2 ^ (n - d) * 2 ^ d := by rw [← Nat.pow_add]; congr 1; omega
      have hDI : (2 : Int) ^ d = ((2 ^ d : Nat) : Int) := by norm_cast
      generalize 2 ^ (n - d) = m at *
      generalize 2 ^ d = D at *
      have e : ((V : Int) - (2 : Int) ^ n) = V + (-(m : Int)) * D := by
        have : ((2 : Int) ^ n) = (m : Int) * D := by exact_mod_cast h2n
        rw [this, Int.neg_mul]; omega
      have hD : (D : Int) ≠ 0 := by omega
      have h3 : ((V / D : Nat) : Int) = (V : Int) / (D : Int) := by exact_mod_cast rfl
      have h4 : (m : Int) * W = m * D - m := by
        have : (W : Int) = D - 1 := by omega
        rw [this, Int.mul_sub, Int.mul_one]
      have h5 : ((2 : Int) ^ n) = (m : Int) * D := by exact_mod_cast h2n
      rw [e, hDI, Int.add_mul_ediv_right _ _ hD]
      push_cast
      rw [h4, h5]
      omega
    · have hk : min d n = n := Nat.min_eq_right (by omega)
      rw [hk] at hW
      have h0 : n - d = 0 := by omega
      have hlt : 2 ^ n < 2 ^ d := Nat.pow_lt_pow_right (by decide) (by omega)
      have hlt' : (2 : Int) ^ n < 2 ^ d := by exact_mod_cast hlt
      have hV2 : (V : Int) < 2 ^ n := by exact_mod_cast hV
      have hWI : (W : Int) + 1 = 2 ^ n := by exact_mod_cast hW
      have hdiv : V / 2 ^ d = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0, hdiv]
      simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add]
      have h6 : (((V : Int) - 2 ^ n) / 2 ^ d) = -1 := by
        have : ((V : Int) - 2 ^ n) = (2 ^ d + V - 2 ^ n) + (-1) * 2 ^ d := by omega
        rw [this, Int.add_mul_ediv_right _ _ (by omega)]
        have : (2 ^ d + V - 2 ^ n : Int) / 2 ^ d = 0 := by
          apply Int.ediv_eq_zero_of_lt <;> omega
        rw [this]; rfl
      rw [h6]
      push_cast
      omega

theorem sval_aright (bs : List Bool) (d : Nat) :
    sval (bs.drop d ++ List.replicate (min d bs.length) (msb bs)) = sval bs / 2 ^ d := by
  by_cases h : bs = []
  · subst h; simp [sval, msb]
  · exact sval_aright_core bs d h

/-- The arithmetic right shift by a constant divides, rounding down. -/
theorem shiftConst_aright_toInt (σ : Asg) (src : Bv) (d : Nat) :
    toInt σ (shiftConst src .aright d) = toInt σ src / 2 ^ d := by
  simp only [toInt, bits_shiftConst_aright]
  simpa using sval_aright (bits σ src) d

/-- `shift(op, SHIFT_ARIGHT, dist)`: the signed value is divided by `2^D`,
rounding down, where `D` is the encoded distance (the distance below 64
distance bits, see `encDist_eq_toNat`). -/
theorem shiftBv_aright_enc {s : P.St} {op dist : Bv}
    (hop : HasBelow.below (P.next s) op) (hd : HasBelow.below (P.next s) dist) :
    Encodes P s (shiftBv P op .aright dist s) (fun _ => True)
      (fun σ out => out.length = op.length ∧
        toInt σ out = toInt σ op / 2 ^ encDistFrom σ dist 0) := by
  have h := shiftStages_rel P .aright (fun xs ys D => sval ys = sval xs / 2 ^ D)
    (fun xs => by simp)
    (fun σ r d => by
      have := shiftConst_aright_toInt σ r d
      simpa [toInt] using this)
    (fun xs ys zs d e h1 h2 => by
      rw [h2, h1, Int.ediv_ediv_of_nonneg (Int.le_of_lt (by exact_mod_cast Nat.two_pow_pos d)),
        Int.pow_add]) dist 0 op s hd hop
  exact h.mono fun σ _ ⟨hl, hv⟩ => ⟨hl, hv⟩

/-! ## Rotations -/

theorem bits_getD (σ : Asg) (r : Bv) (j : Nat) :
    (bits σ r).getD j false = (r.getD j (Lit.const false)).eval σ := by
  simp only [bits, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r[j]? <;> simp

theorem mod_add_cases (n d e : Nat) (hn : 0 < n) :
    (d % n + e % n < n ∧ (d + e) % n = d % n + e % n) ∨
    (n ≤ d % n + e % n ∧ (d + e) % n = d % n + e % n - n) := by
  have hu := Nat.mod_lt d hn
  have hv := Nat.mod_lt e hn
  rw [Nat.add_mod]
  by_cases h : d % n + e % n < n
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The index `ROTATE_LEFT` reads: `(n + i - d % n) % n`. -/
def rotLIdx (n d i : Nat) : Nat := (n + i - d % n) % n

/-- The index `ROTATE_RIGHT` reads: `(i + d % n) % n`. -/
def rotRIdx (n d i : Nat) : Nat := (i + d % n) % n

theorem rotLIdx_comp (n d e i : Nat) (hi : i < n) :
    rotLIdx n d (rotLIdx n e i) = rotLIdx n (d + e) i := by
  have hn : 0 < n := by omega
  have hu := Nat.mod_lt d hn
  have hv := Nat.mod_lt e hn
  have hw := Nat.mod_lt (d + e) hn
  unfold rotLIdx
  have h1 : (n + i - e % n) % n = (i + (n - e % n)) % n := by
    have : n + i - e % n = i + (n - e % n) := by
      generalize e % n = v at hv
      omega
    rw [this]
  have h2 : (n + (i + (n - e % n)) % n - d % n) % n =
      (i + (n - e % n) + (n - d % n)) % n := by
    have : (n + (i + (n - e % n)) % n - d % n) = ((i + (n - e % n)) % n + (n - d % n)) := by
      generalize (i + (n - e % n)) % n = v
      generalize d % n = u at hu
      omega
    rw [this, Nat.mod_add_mod]
  rw [h1, h2]
  have h3 : (n + i - (d + e) % n) % n = (i + (n - (d + e) % n)) % n := by
    have : n + i - (d + e) % n = i + (n - (d + e) % n) := by
      generalize (d + e) % n = v at hw
      omega
    rw [this]
  rw [h3]
  rcases mod_add_cases n d e hn with ⟨h, hw⟩ | ⟨h, hw⟩
  · rw [hw]
    have : i + (n - e % n) + (n - d % n) = (i + (n - (d % n + e % n))) + n := by
      generalize d % n = u at *
      generalize e % n = v at *
      omega
    rw [this, Nat.add_mod_right]
  · rw [hw]
    have : i + (n - e % n) + (n - d % n) = i + (n - (d % n + e % n - n)) := by
      generalize d % n = u at *
      generalize e % n = v at *
      omega
    rw [this]

theorem rotRIdx_comp (n d e i : Nat) :
    rotRIdx n d (rotRIdx n e i) = rotRIdx n (d + e) i := by
  unfold rotRIdx
  have h1 : (i + e % n) % n = (i + e) % n := Nat.add_mod_mod _ _ _
  have h2 : ((i + e) % n + d % n) % n = (i + e + d) % n := by
    rw [Nat.add_mod_mod, Nat.mod_add_mod]
  have h3 : (i + (d + e) % n) % n = (i + (d + e)) % n := Nat.add_mod_mod _ _ _
  rw [h1, h2, h3]
  have : i + e + d = i + (d + e) := by omega
  rw [this]

/-- A rotation by `D`: the output is the input read through an index map. -/
def RotRel (f : Nat → Nat → Nat → Nat) (xs ys : List Bool) (D : Nat) : Prop :=
  ys.length = xs.length ∧ ∀ i, i < xs.length → ys.getD i false = xs.getD (f xs.length D i) false

theorem shiftStages_rot (k : ShiftKind) (f : Nat → Nat → Nat → Nat)
    (hf0 : ∀ n i, i < n → f n 0 i = i)
    (hfl : ∀ n d i, i < n → f n d i < n)
    (hfc : ∀ n d e i, i < n → f n d (f n e i) = f n (d + e) i)
    (hc : ∀ σ r d, RotRel f (bits σ r) (bits σ (shiftConst r k d)) d) :
    ∀ (dist : Bv) (j : Nat) (r : Bv) (s : P.St),
    HasBelow.below (P.next s) dist → HasBelow.below (P.next s) r →
    Encodes P s (shiftStages P k dist j r s) (fun _ => True)
      (fun σ out => out.length = r.length ∧
        RotRel f (bits σ r) (bits σ out) (encDistFrom σ dist j)) :=
  shiftStages_rel P k (RotRel f)
    (fun xs => ⟨rfl, fun i hi => by rw [hf0 _ _ hi]⟩)
    hc
    (fun xs ys zs d e h1 h2 => by
      obtain ⟨l1, v1⟩ := h1
      obtain ⟨l2, v2⟩ := h2
      refine ⟨l2.trans l1, fun i hi => ?_⟩
      rw [v2 i (by omega), l1, v1 _ (hfl _ _ _ (by omega)), hfc _ _ _ _ (by omega)])

theorem shiftConst_rot_bit (σ : Asg) (r : Bv) (k : ShiftKind) (d i : Nat)
    (hi : i < r.length) :
    (bits σ (shiftConst r k d)).getD i false = (shiftBit r k d i).eval σ := by
  rw [bits_getD]
  simp [shiftConst, List.getD_eq_getElem?_getD, hi]

theorem rotL_hc (σ : Asg) (r : Bv) (d : Nat) :
    RotRel rotLIdx (bits σ r) (bits σ (shiftConst r .rotateLeft d)) d := by
  refine ⟨by simp [length_shiftConst], fun i hi => ?_⟩
  simp only [length_bits] at hi
  rw [shiftConst_rot_bit σ r _ d i hi]
  simp only [shiftBit, length_bits, rotLIdx]
  rw [bits_getD]

theorem rotR_hc (σ : Asg) (r : Bv) (d : Nat) :
    RotRel rotRIdx (bits σ r) (bits σ (shiftConst r .rotateRight d)) d := by
  refine ⟨by simp [length_shiftConst], fun i hi => ?_⟩
  simp only [length_bits] at hi
  rw [shiftConst_rot_bit σ r _ d i hi]
  simp only [shiftBit, length_bits, rotRIdx]
  rw [bits_getD]

/-- `shift(op, ROTATE_LEFT, dist)`: bit `i` of the result is bit
`(n + i - D % n) % n` of the operand, where `D` is the encoded distance. -/
theorem shiftBv_rotl_enc {s : P.St} {op dist : Bv}
    (hop : HasBelow.below (P.next s) op) (hd : HasBelow.below (P.next s) dist) :
    Encodes P s (shiftBv P op .rotateLeft dist s) (fun _ => True)
      (fun σ out => out.length = op.length ∧ ∀ i, i < op.length →
        (bits σ out).getD i false =
          (bits σ op).getD ((op.length + i - encDistFrom σ dist 0 % op.length) % op.length)
            false) := by
  have h := shiftStages_rot P .rotateLeft rotLIdx
    (fun n i hi => by
      simp only [rotLIdx, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt hi)
    (fun n d i hi => Nat.mod_lt _ (by omega))
    (fun n d e i hi => rotLIdx_comp n d e i hi)
    (fun σ r d => rotL_hc σ r d) dist 0 op s hd hop
  refine h.mono fun σ _ ⟨hl, hlen, hv⟩ => ⟨hl, fun i hi => ?_⟩
  simpa [rotLIdx] using hv i (by simpa using hi)

/-- `shift(op, ROTATE_RIGHT, dist)`: bit `i` of the result is bit
`(i + D % n) % n` of the operand. -/
theorem shiftBv_rotr_enc {s : P.St} {op dist : Bv}
    (hop : HasBelow.below (P.next s) op) (hd : HasBelow.below (P.next s) dist) :
    Encodes P s (shiftBv P op .rotateRight dist s) (fun _ => True)
      (fun σ out => out.length = op.length ∧ ∀ i, i < op.length →
        (bits σ out).getD i false =
          (bits σ op).getD ((i + encDistFrom σ dist 0 % op.length) % op.length) false) := by
  have h := shiftStages_rot P .rotateRight rotRIdx
    (fun n i hi => by
      simp only [rotRIdx, Nat.zero_mod, Nat.add_zero]
      exact Nat.mod_eq_of_lt hi)
    (fun n d i hi => Nat.mod_lt _ (by omega))
    (fun n d e i hi => rotRIdx_comp n d e i)
    (fun σ r d => rotR_hc σ r d) dist 0 op s hd hop
  refine h.mono fun σ _ ⟨hl, hlen, hv⟩ => ⟨hl, fun i hi => ?_⟩
  simpa [rotRIdx] using hv i (by simpa using hi)

end Flattening
