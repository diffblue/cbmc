/-
Module: Incrementer, negation, tests for special values, equality

`incrementer` increments (`incrementer_enc`); `negate` negates modulo
`2^n` (`negate_enc`); `cond_negate` and `absolute_value` select
(`condNegate_enc`, `absoluteValue_enc`); `is_zero`, `is_not_zero`,
`is_all_ones`, `is_one`, `is_int_min` and `overflow_negate` test for the
value their name says; `equal` tests for equality (`equal_enc`).
-/

import Flattening.Proof.Adder

namespace Flattening

variable (P : PropIface)

/-! ## Bit-list facts -/

theorem val_eq_zero_iff (bs : List Bool) : val bs = 0 ↔ bs.any id = false := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    cases b
    · simp only [val_cons, List.any_cons, id, Bool.toNat_false, Bool.false_or]; rw [← ih]; omega
    · simp

theorem toNat_eq_zero_iff (σ : Asg) (a : Bv) : toNat σ a = 0 ↔ a.any (Lit.eval σ) = false := by
  rw [toNat, val_eq_zero_iff]; simp [bits, List.any_map, Function.comp_def]

theorem val_eq_max_iff (bs : List Bool) : val bs + 1 = 2 ^ bs.length ↔ bs.all id = true := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have := val_lt bs
    cases b <;> simp [Nat.pow_succ, ← ih] <;> omega

theorem toNat_eq_max_iff (σ : Asg) (a : Bv) :
    toNat σ a + 1 = 2 ^ a.length ↔ a.all (Lit.eval σ) = true := by
  have := val_eq_max_iff (bits σ a)
  simp only [length_bits] at this
  rw [toNat, this]; simp [bits, List.all_map, Function.comp_def]

theorem toNat_inj {σ : Asg} {a b : Bv} (hl : a.length = b.length) :
    toNat σ a = toNat σ b ↔ bits σ a = bits σ b := by
  constructor
  · intro h; exact val_inj (by simp [hl]) h
  · intro h; simp [toNat, h]

/-! ## Incrementer and negation -/

theorem incrementer_enc : ∀ (a : Bv) (c : Lit) (s : P.St),
    HasBelow.below (P.next s) a → c.Below (P.next s) →
    Encodes P s (incrementer P a c s) (fun _ => True)
      (fun σ r => r.1.length = a.length ∧
        toNat σ r.1 + 2 ^ a.length * (r.2.eval σ).toNat = toNat σ a + (c.eval σ).toNat)
  | [], c, s, _, hc => Encodes.pure (a := (([], c) : Bv × Lit)) ⟨Bv.below_nil _, hc⟩
      (fun σ => by simp)
  | x :: xs, c, s, ha, hc => by
    rw [Bv.below_cons] at ha
    simp only [incrementer]
    refine Encodes.bind (P.land_enc hc ha.1) fun l1 b1 => ?_
    refine Encodes.bind (P.lxor_enc (ha.1.mono l1) (hc.mono l1)) fun l2 b2 => ?_
    refine Encodes.bind (incrementer_enc xs _ _ (HasBelow.mono (Nat.le_trans l1 l2) ha.2)
      (b1.mono l2)) fun l3 b3 => ?_
    refine Encodes.pure ⟨Bv.below_cons.mpr ⟨b2.mono l3, b3.1⟩, b3.2⟩ ?_
    intro σ ⟨hlen, hv⟩ e2 e1
    refine ⟨by simp [hlen], ?_⟩
    simp only [List.length_cons, toNat_cons]
    rw [e2, pow_succ_mul]
    rw [e1] at hv
    have : (xor (x.eval σ) (c.eval σ)).toNat + 2 * (c.eval σ && x.eval σ).toNat =
        (x.eval σ).toNat + (c.eval σ).toNat := by
      cases x.eval σ <;> cases c.eval σ <;> rfl
    omega

/-- The relation of `negate`: minus the input, modulo `2^n`. -/
def NegRel (σ : Asg) (a r : Bv) : Prop :=
  r.length = a.length ∧ (toNat σ r : Int) = (-(toNat σ a : Int)) % (2 : Int) ^ a.length

theorem negate_enc {s : P.St} {a : Bv} (ha : HasBelow.below (P.next s) a) :
    Encodes P s (negate P a s) (fun _ => True) (fun σ r => NegRel σ a r) := by
  unfold negate
  have h := incrementer_enc P (inverted a) (Lit.const true) s (below_inverted ha) trivial
  refine h.post h.below.1 ?_
  intro σ _ ⟨hlen, hv⟩
  simp only [length_inverted] at hlen hv
  refine ⟨hlen, ?_⟩
  have hm : toNat σ (incrementer P (inverted a) (Lit.const true) s).1.1 =
      (toNat σ (inverted a) + 1) % 2 ^ a.length := by
    have hlt := toNat_lt σ (incrementer P (inverted a) (Lit.const true) s).1.1
    rw [hlen] at hlt
    simp only [Lit.eval_const, Bool.toNat_true] at hv
    rw [← hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hm, Int.natCast_emod]
  have hi := toNat_inverted σ a
  have h2 : ((2 ^ a.length : Nat) : Int) = (2 : Int) ^ a.length := by norm_cast
  rw [h2, Int.emod_eq_add_self_emod (a := -(toNat σ a : Int))]
  congr 1
  have : ((toNat σ (inverted a) : Nat) : Int) + (toNat σ a : Int) + 1 = (2 : Int) ^ a.length := by
    rw [← h2]; exact_mod_cast hi
  push_cast
  omega

theorem negate_length (a : Bv) (s : P.St) : (negate P a s).1.length = a.length := by
  have : ∀ (b : Bv) (c : Lit) (s : P.St), (incrementer P b c s).1.1.length = b.length := by
    intro b
    induction b with
    | nil => intro c s; rfl
    | cons x xs ih => intro c s; simp [incrementer, ih]
  simp [negate, this]

theorem condNegate_enc {s : P.St} {a : Bv} {c : Lit} (ha : HasBelow.below (P.next s) a)
    (hc : c.Below (P.next s)) :
    Encodes P s (condNegate P a c s) (fun _ => True)
      (fun σ r => r.length = a.length ∧
        (toNat σ r : Int) = (if c.eval σ then -(toNat σ a : Int) else toNat σ a) %
          (2 : Int) ^ a.length) := by
  unfold condNegate
  refine Encodes.bind (negate_enc P ha) fun l1 b1 => ?_
  refine (select_enc P c _ a _ (negate_length P a s) (hc.mono l1) b1
    (HasBelow.mono l1 ha)).mono ?_
  intro σ _ ⟨hlen, hsel⟩ ⟨_, hneg⟩
  refine ⟨by rw [hlen, negate_length], ?_⟩
  rw [select_toNat hsel]
  cases c.eval σ with
  | true => simpa using hneg
  | false =>
    have hlt := toNat_lt σ a
    simp only [Bool.false_eq_true, ite_false]
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)]

/-! ## Tests -/

theorem isZero_enc {s : P.St} {a : Bv} (ha : HasBelow.below (P.next s) a) :
    Encodes P s (isZero P a s) (fun _ => True)
      (fun σ o => o.eval σ = decide (toNat σ a = 0)) := by
  unfold isZero
  have h := P.lorL_enc ha
  refine h.post (Lit.below_not.mpr h.below) ?_
  intro σ _ e
  rw [Lit.eval_not, e]
  simp only [toNat_eq_zero_iff]
  cases a.any (Lit.eval σ) <;> rfl

theorem isNotZero_enc {s : P.St} {a : Bv} (ha : HasBelow.below (P.next s) a) :
    Encodes P s (isNotZero P a s) (fun _ => True)
      (fun σ o => o.eval σ = !decide (toNat σ a = 0)) := by
  refine (P.lorL_enc ha).mono ?_
  intro σ _ e
  rw [e]
  simp only [toNat_eq_zero_iff]
  cases a.any (Lit.eval σ) <;> rfl

theorem isAllOnes_enc {s : P.St} {a : Bv} (ha : HasBelow.below (P.next s) a) :
    Encodes P s (isAllOnes P a s) (fun _ => True)
      (fun σ o => o.eval σ = decide (toNat σ a + 1 = 2 ^ a.length)) := by
  refine (P.landL_enc ha).mono ?_
  intro σ _ e
  rw [e]
  simp only [toNat_eq_max_iff]
  cases a.all (Lit.eval σ) <;> rfl

theorem equalBits_enc : ∀ (a b : Bv) (s : P.St), a.length = b.length →
    HasBelow.below (P.next s) a → HasBelow.below (P.next s) b →
    Encodes P s (equalBits P a b s) (fun _ => True)
      (fun σ r => r.all (Lit.eval σ) = decide (bits σ a = bits σ b))
  | [], [], s, _, _, _ => Encodes.pure (Bv.below_nil _) (fun σ => by simp)
  | x :: xs, y :: ys, s, hl, ha, hb => by
    rw [Bv.below_cons] at ha hb
    simp only [equalBits]
    refine Encodes.bind (P.lequal_enc ha.1 hb.1) fun l1 b1 => ?_
    refine Encodes.bind (equalBits_enc xs ys _ (by simpa using hl) (HasBelow.mono l1 ha.2)
      (HasBelow.mono l1 hb.2)) fun l2 b2 => ?_
    refine Encodes.pure (Bv.below_cons.mpr ⟨b1.mono l2, b2⟩) ?_
    intro σ hv e
    simp only [List.all_cons, hv, e, bits_cons, List.cons.injEq]
    cases x.eval σ <;> cases y.eval σ <;> simp
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl

theorem equal_enc {s : P.St} {a b : Bv} (hl : a.length = b.length)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (equal P a b s) (fun _ => True)
      (fun σ o => o.eval σ = decide (toNat σ a = toNat σ b)) := by
  unfold equal
  refine Encodes.bind (equalBits_enc P a b s hl ha hb) fun _ b1 => ?_
  refine (P.landL_enc b1).mono ?_
  intro σ _ e2 e1
  rw [e2, e1]
  simp only [toNat_inj hl]

theorem setEqualBv_enc : ∀ (a b : Bv) (s : P.St), a.length = b.length →
    HasBelow.below (P.next s) a → HasBelow.below (P.next s) b →
    Encodes P s ((), setEqualBv P a b s) (fun σ => bits σ a = bits σ b) (fun _ _ => True)
  | [], [], s, _, _, _ =>
    (Encodes.pure (P := P) (a := ()) (s := s) (R := fun _ _ => True) trivial
      (fun _ => trivial)).weaken (fun _ _ => trivial) (fun _ _ _ => ⟨rfl, trivial⟩)
  | x :: xs, y :: ys, s, hl, ha, hb => by
    rw [Bv.below_cons] at ha hb
    simp only [setEqualBv]
    refine Encodes.bindQ (P.setEqual_enc ha.1 hb.1)
      (Q₂ := fun σ => bits σ xs = bits σ ys) ?_ ?_ ?_ ?_ fun l1 _ => ?_
    · intro σ σ' hag h
      have hx := Lit.eval_agree hag ha.1
      have hy := Lit.eval_agree hag hb.1
      have hxs := bits_agree hag ha.2
      have hys := bits_agree hag hb.2
      simp only [bits_cons, List.cons.injEq] at h ⊢
      rw [← hx, ← hy, ← hxs, ← hys]; exact h
    · intro σ h; simp only [bits_cons, List.cons.injEq] at h; exact h.1
    · intro σ h1 _ h2; simp only [bits_cons, h1, h2]
    · intro σ h _; simp only [bits_cons, List.cons.injEq] at h; exact h.2
    · exact (setEqualBv_enc xs ys _ (by simpa using hl) (HasBelow.mono l1 ha.2)
        (HasBelow.mono l1 hb.2)).mono fun _ _ _ _ _ => trivial
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl

/-! ## The sign bit and the minimum value -/

theorem signBit_concat (L : Bv) (m : Lit) : signBit (L ++ [m]) = m := by
  simp [signBit]

theorem dropLast_concat' {α : Type} (L : List α) (m : α) : (L ++ [m]).dropLast = L := by
  simp

theorem toNat_concat (σ : Asg) (L : Bv) (m : Lit) :
    toNat σ (L ++ [m]) = toNat σ L + 2 ^ L.length * (m.eval σ).toNat := by
  rw [toNat_append]; simp

/-- `INT_MIN`: only the sign bit set. -/
theorem isMin_iff (σ : Asg) (L : Bv) (m : Lit) :
    toNat σ (L ++ [m]) = 2 ^ L.length ↔ m.eval σ = true ∧ toNat σ L = 0 := by
  rw [toNat_concat]
  have := toNat_lt σ L
  cases m.eval σ <;> simp <;> omega

theorem overflowNegate_enc {s : P.St} {L : Bv} {m : Lit}
    (ha : HasBelow.below (P.next s) (L ++ [m])) :
    Encodes P s (overflowNegate P (L ++ [m]) s) (fun _ => True)
      (fun σ o => o.eval σ = decide (toNat σ (L ++ [m]) = 2 ^ L.length)) := by
  unfold overflowNegate
  rw [dropLast_concat', signBit_concat]
  rw [Bv.below_append] at ha
  have hm : m.Below (P.next s) := ha.2 m (List.mem_singleton_self m)
  refine Encodes.bind (P.lorL_enc ha.1) fun l1 b1 => ?_
  refine (P.land_enc (hm.mono l1) (Lit.below_not.mpr b1)).mono ?_
  intro σ _ e2 e1
  rw [e2, Lit.eval_not, e1]
  simp only [isMin_iff, toNat_eq_zero_iff]
  generalize m.eval σ = p
  generalize L.any (Lit.eval σ) = q
  cases p <;> cases q <;> rfl

theorem isIntMin_enc {s : P.St} {L : Bv} {m : Lit}
    (ha : HasBelow.below (P.next s) (L ++ [m])) :
    Encodes P s (isIntMin P (L ++ [m]) s) (fun _ => True)
      (fun σ o => o.eval σ = decide (toNat σ (L ++ [m]) = 2 ^ L.length)) := by
  unfold isIntMin
  rw [dropLast_concat', signBit_concat]
  have ha' : HasBelow.below (P.next s) (L ++ [m.not]) := by
    rw [Bv.below_append] at ha ⊢
    exact ⟨ha.1, by simpa using ha.2⟩
  refine (isZero_enc P ha').mono ?_
  intro σ _ e
  rw [e]
  simp only [toNat_concat, Lit.eval_not]
  have := toNat_lt σ L
  generalize m.eval σ = p
  cases p <;> simp <;> omega

theorem isOne_enc {s : P.St} {x : Lit} {xs : Bv} (ha : HasBelow.below (P.next s) (x :: xs)) :
    Encodes P s (isOne P (x :: xs) s) (fun _ => True)
      (fun σ o => o.eval σ = decide (toNat σ (x :: xs) = 1)) := by
  unfold isOne
  rw [Bv.below_cons] at ha
  simp only [List.tail_cons, List.headD_cons]
  refine Encodes.bind (isZero_enc P ha.2) fun l1 b1 => ?_
  refine (P.land_enc b1 (ha.1.mono l1)).mono ?_
  intro σ _ e2 e1
  rw [e2, e1, toNat_cons]
  cases x.eval σ <;> simp <;> omega

/-- `a` as `dropLast ++ [sign bit]`. -/
theorem concat_of_ne_nil {a : Bv} (h : a ≠ []) : ∃ L m, a = L ++ [m] := by
  rcases eq_nil_or_concat' a with h' | h'
  · exact absurd h' h
  · exact h'

/-- A constraint `l_set_to(l, b)` followed by an encoding that assumes
nothing: the whole assumes `l = b`. -/
theorem lsetTo_then {β : Type} [HasBelow β] {s : P.St} {l : Lit} {b : Bool}
    {k : P.St → β × P.St} {R : Asg → β → Prop} (hl : l.Below (P.next s))
    (hk : P.next s ≤ P.next (P.lsetTo l b s) →
      Encodes P (P.lsetTo l b s) (k (P.lsetTo l b s)) (fun _ => True) R) :
    Encodes P s (k (P.lsetTo l b s)) (fun σ => l.eval σ = b) R := by
  have h1 := P.lsetTo_enc b hl
  refine Encodes.bindQ h1 (Q₂ := fun _ => True) ?_ (fun _ h => h) (fun _ h _ _ => h)
    (fun _ _ _ => trivial) fun l1 _ => (hk l1).mono fun _ _ h _ _ => h
  intro σ σ' hag h; rwa [← Lit.eval_agree hag hl]

theorem negateNoOverflow_enc {s : P.St} {L : Bv} {m : Lit}
    (ha : HasBelow.below (P.next s) (L ++ [m])) :
    Encodes P s (negateNoOverflow P (L ++ [m]) s)
      (fun σ => toNat σ (L ++ [m]) ≠ 2 ^ L.length) (fun σ r => NegRel σ (L ++ [m]) r) := by
  unfold negateNoOverflow
  refine Encodes.bindQ (overflowNegate_enc P ha)
    (Q₂ := fun σ => (overflowNegate P (L ++ [m]) s).1.eval σ = false) ?_ (fun _ _ => trivial)
    ?_ ?_ fun l1 b1 => ?_
  · intro σ σ' hag h; rwa [← toNat_agree hag ha]
  · intro σ _ e h; rw [e] at h; simpa using h
  · intro σ h e; rw [e]; simpa using h
  · refine (lsetTo_then P b1 fun l2 => negate_enc P (HasBelow.mono (Nat.le_trans l1 l2) ha)).mono
      fun _ _ h _ _ => h

theorem condNegateNoOverflow_enc {s : P.St} {L : Bv} {m c : Lit}
    (ha : HasBelow.below (P.next s) (L ++ [m])) (hc : c.Below (P.next s)) :
    Encodes P s (condNegateNoOverflow P (L ++ [m]) c s)
      (fun σ => c.eval σ = true → toNat σ (L ++ [m]) ≠ 2 ^ L.length)
      (fun σ r => r.length = L.length + 1 ∧
        (toNat σ r : Int) = (if c.eval σ then -(toNat σ (L ++ [m]) : Int)
          else toNat σ (L ++ [m])) % (2 : Int) ^ (L.length + 1)) := by
  unfold condNegateNoOverflow
  have e12 : Encodes P s (P.limplies c (overflowNegate P (L ++ [m]) s).1.not
      (overflowNegate P (L ++ [m]) s).2) (fun _ => True)
      (fun σ i => i.eval σ = (!c.eval σ || !decide (toNat σ (L ++ [m]) = 2 ^ L.length))) := by
    refine Encodes.bind (overflowNegate_enc P ha) fun l1 b1 => ?_
    refine (P.limplies_enc (hc.mono l1) (Lit.below_not.mpr b1)).mono ?_
    intro σ _ e2 e1
    rw [e2, Lit.eval_not, e1]
  refine Encodes.bindQ e12 (Q₂ := fun σ => (P.limplies c (overflowNegate P (L ++ [m]) s).1.not
      (overflowNegate P (L ++ [m]) s).2).1.eval σ = true) ?_ (fun _ _ => trivial) ?_ ?_
    fun l2 b2 => ?_
  · intro σ σ' hag h hcv
    rw [← toNat_agree hag ha]; exact h (by rwa [Lit.eval_agree hag hc])
  · intro σ _ e h hcv
    rw [e, hcv] at h; simpa using h
  · intro σ h e; rw [e]
    cases hcv : c.eval σ
    · rfl
    · simpa using h hcv
  · refine (lsetTo_then P b2 fun l3 =>
      condNegate_enc P (HasBelow.mono (Nat.le_trans l2 l3) ha)
        (hc.mono (Nat.le_trans l2 l3))).mono ?_
    intro σ _ ⟨hlen, hv⟩ _ _
    exact ⟨by simpa using hlen, by simpa using hv⟩

end Flattening
