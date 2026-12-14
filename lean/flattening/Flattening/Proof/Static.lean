/-
Module: The static functions and the unsigned overflow tests

Values of `extension` (`zero_extension` keeps the unsigned value,
`sign_extension` the two's-complement value), `concatenate`, `extract`,
`extract_lsb`, `extract_msb` and `build_constant`; and the unsigned cases
of `overflow_add` and `overflow_sub`.
-/

import Flattening.Proof.Divider

namespace Flattening

variable (P : PropIface)

theorem toNat_concatenate (σ : Asg) (a b : Bv) :
    toNat σ (concatenate a b) = toNat σ a + 2 ^ a.length * toNat σ b := toNat_append σ a b

theorem toNat_extractLsb (σ : Asg) (a : Bv) (n : Nat) :
    toNat σ (extractLsb a n) = toNat σ a % 2 ^ n := toNat_take σ a n

theorem toNat_extractMsb (σ : Asg) (a : Bv) (n : Nat) :
    toNat σ (extractMsb a n) = toNat σ a / 2 ^ (a.length - n) := toNat_drop σ a _

theorem toNat_extract (σ : Asg) (a : Bv) (first last : Nat) :
    toNat σ (extract a first last) = toNat σ a % 2 ^ (last + 1) / 2 ^ first := by
  rw [extract, toNat_drop, toNat_take]

theorem toNat_buildConstant_int (σ : Asg) (n : Int) (w : Nat) :
    (toNat σ (buildConstant n w) : Int) = n % (2 : Int) ^ w := by
  unfold buildConstant toNat bits
  rw [List.map_map]
  have : (Lit.eval σ ∘ Lit.const) = id := by funext b; rfl
  rw [this, List.map_id, val_natBits]
  have hpos : (0 : Int) < ((2 ^ w : Nat) : Int) := by exact_mod_cast two_pow_pos w
  have hnn : 0 ≤ n % ((2 ^ w : Nat) : Int) := Int.emod_nonneg _ (by omega)
  have hlt : (n % ((2 ^ w : Nat) : Int)).toNat < 2 ^ w := by
    have := Int.emod_lt_of_pos n hpos; omega
  rw [Nat.mod_eq_of_lt hlt, Int.toNat_of_nonneg hnn]
  norm_cast

/-- `zero_extension` keeps the unsigned value. -/
theorem toNat_zeroExtension (σ : Asg) (a : Bv) (n : Nat) (h : a.length ≤ n) :
    toNat σ (extension a n .unsigned) = toNat σ a := by
  simp only [extension, List.take_of_length_le h]
  have : (if (Rep.unsigned = Rep.signed ∧ a ≠ []) then signBit a else Lit.const false) =
      Lit.const false := by simp
  rw [this, toNat_append]
  have : toNat σ (List.replicate (n - a.length) (Lit.const false)) = 0 := toNat_zeros σ _
  rw [this]; simp

theorem val_replicate_true (k : Nat) : val (List.replicate k true) + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, Nat.pow_succ]; omega

/-- `sign_extension` keeps the two's-complement value. -/
theorem toInt_signExtension (σ : Asg) (L : Bv) (m : Lit) (n : Nat) (h : L.length + 1 ≤ n) :
    toInt σ (extension (L ++ [m]) n .signed) = toInt σ (L ++ [m]) := by
  have hlen : (L ++ [m]).length ≤ n := by simpa using h
  unfold extension
  rw [List.take_of_length_le hlen]
  have : (if (Rep.signed = Rep.signed ∧ L ++ [m] ≠ []) then signBit (L ++ [m])
      else Lit.const false) = m := by simp [signBit_concat]
  rw [this]
  simp only [List.length_append, List.length_singleton]
  generalize hk : n - (L.length + 1) = k
  have hb : bits σ (List.replicate k m) = List.replicate k (m.eval σ) := by
    simp [bits, List.map_replicate]
  simp only [toInt, bits_append, bits_cons, bits_nil, hb]
  cases k with
  | zero => simp
  | succ k =>
    rw [List.replicate_succ']
    simp only [← List.append_assoc]
    rw [sval_concat, sval_concat]
    simp only [List.length_append, List.length_singleton, List.length_replicate]
    rw [val_append, val_concat]
    simp only [List.length_append, List.length_singleton, length_bits]
    cases m.eval σ with
    | false =>
      simp [val_replicate_false]
    | true =>
      have := val_replicate_true k
      simp only [Bool.toNat_true, ite_true]
      push_cast
      have e : ((2 : Int) ^ (L.length + 1 + k)) = 2 ^ (L.length + 1) * 2 ^ k := by
        rw [Int.pow_add]
      have e2 : (2 : Int) ^ (L.length + 1) = 2 * 2 ^ L.length := by rw [Int.pow_succ]; omega
      have e3 : ((val (List.replicate k true) : Nat) : Int) + 1 = 2 ^ k := by exact_mod_cast this
      rw [e, e2]
      have : (2 * (2 : Int) ^ L.length) * ((val (List.replicate k true) : Nat) : Int) =
          2 * 2 ^ L.length * 2 ^ k - 2 * 2 ^ L.length := by
        rw [← e3]; rw [Int.mul_add, Int.mul_one]; omega
      omega

/-! ## Unsigned overflow -/

theorem overflowAdd_unsigned_enc {s : P.St} {a b : Bv} (hl : a.length = b.length)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (overflowAdd P a b .unsigned s) (fun _ => True)
      (fun σ o => o.eval σ = decide (2 ^ a.length ≤ toNat σ a + toNat σ b)) := by
  unfold overflowAdd
  refine (carryOut_enc P a b (Lit.const false) s hl ha hb trivial).mono fun σ _ hc => ?_
  have h1 := toNat_lt σ a
  have h2 := toNat_lt σ b
  rw [← hl] at h2
  simp only [Lit.eval_const, Bool.toNat_false, Nat.add_zero] at hc
  apply Bool.eq_of_toNat_eq
  rw [hc]
  by_cases h : 2 ^ a.length ≤ toNat σ a + toNat σ b
  · simp only [h, decide_true, Bool.toNat_true]
    have : toNat σ a + toNat σ b = 2 ^ a.length + (toNat σ a + toNat σ b - 2 ^ a.length) := by
      omega
    rw [this, Nat.add_comm, Nat.add_div_right _ (two_pow_pos _), Nat.div_eq_of_lt (by omega)]
  · simp only [h, decide_false, Bool.toNat_false]
    exact Nat.div_eq_of_lt (by omega)

theorem overflowSub_unsigned_enc {s : P.St} {a b : Bv} (hl : a.length = b.length)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (overflowSub P a b .unsigned s) (fun _ => True)
      (fun σ o => o.eval σ = decide (toNat σ a < toNat σ b)) := by
  unfold overflowSub
  have h := carryOut_sub_eval P hl ha hb
  refine h.post (Lit.below_not.mpr h.below) fun σ _ hc => ?_
  rw [Lit.eval_not, hc]
  rcases Nat.lt_or_ge (toNat σ a) (toNat σ b) with h | h
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.not_lt.mpr h]

/-- `absolute_value`. -/
theorem absoluteValue_enc {s : P.St} {L : Bv} {m : Lit} (ha : HasBelow.below (P.next s) (L ++ [m])) :
    Encodes P s (absoluteValue P (L ++ [m]) s) (fun _ => True)
      (fun σ r => r.length = L.length + 1 ∧ toNat σ r = (toInt σ (L ++ [m])).natAbs) := by
  unfold absoluteValue
  rw [signBit_concat]
  have hm : m.Below (P.next s) := by
    rw [Bv.below_append] at ha; exact ha.2 m (List.mem_singleton_self _)
  refine (condNegate_enc P ha hm).mono fun σ _ ⟨hl, hv⟩ => ?_
  simp only [List.length_append, List.length_singleton] at hl hv
  exact ⟨hl, (condNeg_abs σ L m hv).1⟩

end Flattening
