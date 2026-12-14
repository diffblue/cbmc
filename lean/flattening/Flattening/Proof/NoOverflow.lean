/-
Module: Encodings that assume the absence of overflow

`adderNoOverflow_unsigned_enc`: `adder_no_overflow` for unsigned operands
adds exactly, and constrains exactly the assignments in which the sum does
not overflow (or the difference does not go below zero).
-/

import Flattening.Proof.Multiplier

namespace Flattening

variable (P : PropIface)

theorem adderNoOverflow_unsigned_enc {s : P.St} {a b : Bv} (subtract : Bool)
    (hl : a.length = b.length)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (adderNoOverflow P a b subtract .unsigned s)
      (fun σ => if subtract then toNat σ b ≤ toNat σ a
        else toNat σ a + toNat σ b < 2 ^ a.length)
      (fun σ r => r.length = a.length ∧
        (toNat σ r : Int) = toNat σ a + (if subtract then -(toNat σ b : Int) else toNat σ b)) := by
  unfold adderNoOverflow
  have hi : ∀ σ, toNat σ (inverted b) + toNat σ b + 1 = 2 ^ a.length := by
    intro σ; rw [hl]; exact toNat_inverted σ b
  have hQ : InputOnly (P.next s) (fun σ => if subtract then toNat σ b ≤ toNat σ a
      else toNat σ a + toNat σ b < 2 ^ a.length) := by
    intro σ σ' hag h
    rwa [← toNat_agree hag ha, ← toNat_agree hag hb]
  cases subtract with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hQ ⊢
    have h1 := adder_enc P a b (Lit.const false) s hl ha hb trivial
    refine Encodes.bindQ h1 (Q₂ := fun σ => (adder P a b (Lit.const false) s).1.2.eval σ = false)
      hQ (fun _ _ => trivial) ?_ ?_ fun l1 b1 => ?_
    · intro σ _ ⟨hlen, hv⟩ hc
      rw [hc] at hv
      have := toNat_lt σ (adder P a b (Lit.const false) s).1.1
      rw [hlen] at this
      simp at hv; omega
    · intro σ hq ⟨hlen, hv⟩
      have := toNat_lt σ (adder P a b (Lit.const false) s).1.1
      rw [hlen] at this
      cases h : Lit.eval σ (adder P a b (Lit.const false) s).1.2
      · rfl
      · rw [h] at hv; simp at hv; omega
    · have h2 := P.lsetTo_enc false b1.2
      refine h2.post (HasBelow.mono (by rw [P.lsetTo_next]; exact Nat.le_refl _) b1.1) ?_
      intro σ hc _ _ ⟨hlen, hv⟩
      refine ⟨hlen, ?_⟩
      rw [hc] at hv
      simp at hv; omega
  | true =>
    simp only [ite_true] at hQ ⊢
    have h1 := adder_enc P a (inverted b) (Lit.const true) s (by simp [hl]) ha (below_inverted hb)
      trivial
    refine Encodes.bindQ h1
      (Q₂ := fun σ => (adder P a (inverted b) (Lit.const true) s).1.2.eval σ = true)
      hQ (fun _ _ => trivial) ?_ ?_ fun l1 b1 => ?_
    · intro σ _ ⟨hlen, hv⟩ hc
      rw [hc] at hv
      have := hi σ
      simp at hv; omega
    · intro σ hq ⟨hlen, hv⟩
      have := toNat_lt σ (adder P a (inverted b) (Lit.const true) s).1.1
      rw [hlen] at this
      have := hi σ
      cases h : Lit.eval σ (adder P a (inverted b) (Lit.const true) s).1.2
      · rw [h] at hv; simp at hv; omega
      · rfl
    · have h2 := P.lsetTo_enc true b1.2
      refine h2.post (HasBelow.mono (by rw [P.lsetTo_next]; exact Nat.le_refl _) b1.1) ?_
      intro σ hc _ _ ⟨hlen, hv⟩
      refine ⟨hlen, ?_⟩
      rw [hc] at hv
      have := hi σ
      simp at hv; omega

/-! ## `unsigned_multiplier_no_overflow` -/

theorem noOverflowShiftedOut_enc (x : Lit) : ∀ (ys : Bv) (s : P.St),
    x.Below (P.next s) → HasBelow.below (P.next s) ys →
    Encodes P s ((), noOverflowShiftedOut P x ys s)
      (fun σ => x.eval σ = true → toNat σ ys = 0) (fun _ _ => True)
  | [], s, _, _ => (Encodes.pure (P := P) (a := ()) (s := s) (R := fun _ _ => True) trivial
      (fun _ => trivial)).weaken (fun _ _ => trivial) (fun _ _ _ => ⟨fun _ => rfl, trivial⟩)
  | y :: ys, s, hx, hy => by
    rw [Bv.below_cons] at hy
    simp only [noOverflowShiftedOut]
    have hQ : InputOnly (P.next s) (fun σ => x.eval σ = true → toNat σ (y :: ys) = 0) := by
      intro σ σ' hag h hx'
      rw [← toNat_agree hag (Bv.below_cons.mpr hy)]
      exact h (by rwa [Lit.eval_agree hag hx])
    -- land(y, x), then l_set_to_false, then the rest
    have e1 := P.land_enc hy.1 hx
    have e12 : Encodes P s ((), P.lsetTo (P.land y x s).1 false (P.land y x s).2)
        (fun σ => (y.eval σ && x.eval σ) = false) (fun _ _ => True) := by
      refine Encodes.bindQ e1 (Q₂ := fun σ => (P.land y x s).1.eval σ = false) ?_
        (fun _ _ => trivial) ?_ ?_ fun l1 b1 => ?_
      · intro σ σ' hag h; rwa [← Lit.eval_agree hag hy.1, ← Lit.eval_agree hag hx]
      · intro σ _ e h; rw [← e]; exact h
      · intro σ h e; rw [e]; exact h
      · exact (P.lsetTo_enc false b1).mono fun _ _ _ _ _ => trivial
    refine Encodes.bindQ e12 (Q₂ := fun σ => x.eval σ = true → toNat σ ys = 0) hQ ?_ ?_ ?_
      fun l1 _ => ?_
    · intro σ h
      cases hxv : x.eval σ
      · simp
      · have := h hxv; rw [toNat_cons] at this
        cases hyv : y.eval σ <;> simp_all
    · intro σ h1 _ h2 hxv
      rw [toNat_cons, h2 hxv]
      rw [hxv] at h1; simp at h1; simp [h1]
    · intro σ h _ hxv
      have := h hxv; rw [toNat_cons] at this; omega
    · exact (noOverflowShiftedOut_enc x ys _ (hx.mono l1) (HasBelow.mono l1 hy.2)).mono
        fun _ _ _ _ _ => trivial

theorem adderNoOverflow_length (a b : Bv) (subtract : Bool) (s : P.St) (hl : a.length = b.length) :
    (adderNoOverflow P a b subtract .unsigned s).1.length = a.length := by
  unfold adderNoOverflow
  exact adder_length P _ _ _ _ (by cases subtract <;> simp [hl])

theorem step_ring (x X' S B : Nat) :
    (x + 2 * X') * S * B = x * (S * B) + X' * (2 * S) * B := by
  rw [Nat.add_mul, Nat.add_mul]
  congr 1
  · rw [Nat.mul_assoc]
  · rw [Nat.mul_comm 2 X', Nat.mul_assoc X' 2 S]

theorem mulNoOverflowLoop_length (b : Bv) (n : Nat) (hbn : b.length = n) :
    ∀ (xs : Bv) (sum : Nat) (product : Bv) (s : P.St), sum + xs.length = n →
      product.length = n → (mulNoOverflowLoop P b xs sum product s).1.length = n
  | [], _, _, _, _, hp => hp
  | x :: xs, sum, product, s, hn, hp => by
    simp only [List.length_cons] at hn
    simp only [mulNoOverflowLoop]
    split
    · apply mulNoOverflowLoop_length b n hbn xs (sum + 1) _ _ (by omega)
      rw [adderNoOverflow_length P _ _ _ _ (by
        simp [zeros, landEach_length, hbn, hp]; omega), hp]
    · exact mulNoOverflowLoop_length b n hbn xs (sum + 1) _ _ (by omega) hp

theorem unsignedMultiplierNoOverflow_length (a b : Bv) (s : P.St) (hl : a.length = b.length) :
    (unsignedMultiplierNoOverflow P a b s).1.length = a.length :=
  mulNoOverflowLoop_length P b a.length hl.symm a 0 _ s (by simp) (by simp [zeros])

theorem zeros_below (n k : Nat) : HasBelow.below n (zeros k) := by
  intro l hl; rw [zeros, List.mem_replicate] at hl; rw [hl.2]; trivial

theorem mulNoOverflowLoop_enc (b : Bv) (n : Nat) (hbn : b.length = n) :
    ∀ (xs : Bv) (sum : Nat) (product : Bv) (s : P.St), sum + xs.length = n →
    product.length = n → HasBelow.below (P.next s) b → HasBelow.below (P.next s) xs →
    HasBelow.below (P.next s) product →
    Encodes P s (mulNoOverflowLoop P b xs sum product s)
      (fun σ => toNat σ product + toNat σ xs * 2 ^ sum * toNat σ b < 2 ^ n)
      (fun σ r => r.length = n ∧
        toNat σ r = toNat σ product + toNat σ xs * 2 ^ sum * toNat σ b)
  | [], sum, product, s, _, hpl, _, _, hp =>
    (Encodes.pure (P := P) (s := s) (R := fun σ r => r.length = n ∧
        toNat σ r = toNat σ product + toNat σ ([] : Bv) * 2 ^ sum * toNat σ b) hp
      (fun σ => ⟨hpl, by simp⟩)).weaken (fun _ _ => trivial)
      (fun σ _ h => ⟨by have := toNat_lt σ product; rw [hpl] at this; simpa using this, h⟩)
  | x :: xs, sum, product, s, hn, hpl, hb, hx, hp => by
    rw [Bv.below_cons] at hx
    simp only [List.length_cons] at hn
    simp only [mulNoOverflowLoop]
    by_cases h0 : x ≠ Lit.const false
    · rw [ite_pos' h0]
      have hbt : HasBelow.below (P.next s) (b.take (xs.length + 1)) :=
        fun l hl => hb l (List.mem_of_mem_take hl)
      have hpp := landEach_enc P x (b.take (xs.length + 1)) s hx.1 hbt
      have hzl : (zeros sum ++ (landEach P x (b.take (xs.length + 1)) s).1).length = n := by
        simp [zeros, landEach_length, hbn]; omega
      -- the partial product and the addition, as one encoding
      have eAB : Encodes P s (adderNoOverflow P product
          (zeros sum ++ (landEach P x (b.take (xs.length + 1)) s).1) false .unsigned
          (landEach P x (b.take (xs.length + 1)) s).2)
          (fun σ => toNat σ product + 2 ^ sum *
            (if x.eval σ then toNat σ b % 2 ^ (xs.length + 1) else 0) < 2 ^ n)
          (fun σ r => r.length = n ∧ toNat σ r = toNat σ product + 2 ^ sum *
            (if x.eval σ then toNat σ b % 2 ^ (xs.length + 1) else 0)) := by
        refine Encodes.bindQ hpp (Q₂ := fun σ => toNat σ product +
            toNat σ (zeros sum ++ (landEach P x (b.take (xs.length + 1)) s).1) < 2 ^ n) ?_
          (fun _ _ => trivial) ?_ ?_ fun l1 b1 => ?_
        · intro σ σ' hag h
          rwa [← toNat_agree hag hp, ← toNat_agree hag hb, ← Lit.eval_agree hag hx.1]
        · intro σ _ ⟨_, hv⟩ h
          rw [toNat_append, toNat_zeros, hv, toNat_take] at h
          simpa [zeros] using h
        · intro σ h ⟨_, hv⟩
          rw [toNat_append, toNat_zeros, hv, toNat_take]
          simpa [zeros] using h
        · refine (adderNoOverflow_unsigned_enc P false (by rw [hpl, hzl])
            (HasBelow.mono l1 hp) (Bv.below_append.mpr ⟨zeros_below _ _, b1⟩)).weaken
            ?_ ?_
          · intro σ h; simpa [hpl] using h
          · intro σ hq ⟨hlen, hv⟩
            refine ⟨by simpa [hpl] using hq, fun _ ⟨_, hpv⟩ => ⟨by rw [hlen, hpl], ?_⟩⟩
            rw [toNat_append, toNat_zeros, hpv, toNat_take] at hv
            simp only [zeros, List.length_replicate, Nat.zero_add, Bool.false_eq_true,
              ite_false] at hv
            exact_mod_cast hv
      have hal : (adderNoOverflow P product
          (zeros sum ++ (landEach P x (b.take (xs.length + 1)) s).1) false .unsigned
          (landEach P x (b.take (xs.length + 1)) s).2).1.length = n := by
        rw [adderNoOverflow_length P _ _ _ _ (by rw [hpl, hzl]), hpl]
      have l1 := eAB.next_le
      have b1 := eAB.below
      have hbd : HasBelow.below (P.next s) (b.drop (xs.length + 1)) :=
        fun l hl => hb l (List.mem_of_mem_drop hl)
      have eS := noOverflowShiftedOut_enc P x (b.drop (xs.length + 1)) _ (hx.1.mono l1)
        (HasBelow.mono l1 hbd)
      have eCD := Encodes.bindQ eS (Q := fun σ => (x.eval σ = true →
          toNat σ (b.drop (xs.length + 1)) = 0) ∧
          toNat σ (adderNoOverflow P product
            (zeros sum ++ (landEach P x (b.take (xs.length + 1)) s).1) false .unsigned
            (landEach P x (b.take (xs.length + 1)) s).2).1 +
          toNat σ xs * 2 ^ (sum + 1) * toNat σ b < 2 ^ n)
        (Q₂ := fun σ => toNat σ (adderNoOverflow P product
            (zeros sum ++ (landEach P x (b.take (xs.length + 1)) s).1) false .unsigned
            (landEach P x (b.take (xs.length + 1)) s).2).1 +
          toNat σ xs * 2 ^ (sum + 1) * toNat σ b < 2 ^ n)
        (R := fun σ r => r.length = n ∧ toNat σ r = toNat σ (adderNoOverflow P product
            (zeros sum ++ (landEach P x (b.take (xs.length + 1)) s).1) false .unsigned
            (landEach P x (b.take (xs.length + 1)) s).2).1 +
          toNat σ xs * 2 ^ (sum + 1) * toNat σ b)
        (fun σ σ' hag h => by
          simp only at h ⊢
          rw [← Lit.eval_agree hag (hx.1.mono l1), ← toNat_agree hag (HasBelow.mono l1 hbd),
            ← toNat_agree hag b1, ← toNat_agree hag (HasBelow.mono l1 hx.2),
            ← toNat_agree hag (HasBelow.mono l1 hb)]
          exact h)
        (fun _ h => h.1) (fun _ h _ h2 => ⟨h, h2⟩) (fun _ h _ => h.2)
        (fun l2 _ => (mulNoOverflowLoop_enc b n hbn xs (sum + 1) _ _ (by omega) hal
          (HasBelow.mono (Nat.le_trans l1 l2) hb) (HasBelow.mono (Nat.le_trans l1 l2) hx.2)
          (HasBelow.mono l2 b1)).mono fun _ _ h _ _ => h)
      have h2n : 2 ^ n = 2 ^ sum * 2 ^ (xs.length + 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hs1 : 2 ^ (sum + 1) = 2 * 2 ^ sum := by rw [Nat.pow_succ, Nat.mul_comm]
      refine Encodes.bindQ eAB (Q₂ := fun σ => (x.eval σ = true →
          toNat σ (b.drop (xs.length + 1)) = 0) ∧
          toNat σ (adderNoOverflow P product
            (zeros sum ++ (landEach P x (b.take (xs.length + 1)) s).1) false .unsigned
            (landEach P x (b.take (xs.length + 1)) s).2).1 +
          toNat σ xs * 2 ^ (sum + 1) * toNat σ b < 2 ^ n) ?_ ?_ ?_ ?_
        fun _ _ => eCD.mono fun σ hq h _ hr1 => ?_
      · intro σ σ' hag h
        rwa [← toNat_agree hag hp, ← toNat_agree hag (Bv.below_cons.mpr hx),
          ← toNat_agree hag hb]
      · intro σ h
        rw [toNat_cons, step_ring] at h
        cases hxv : x.eval σ
        · simp only [hxv, Bool.toNat_false, Nat.zero_mul, Nat.zero_add, Bool.false_eq_true,
            ite_false, Nat.mul_zero, Nat.add_zero] at h ⊢
          omega
        · simp only [hxv, Bool.toNat_true, Nat.one_mul, ite_true] at h ⊢
          have := Nat.mod_le (toNat σ b) (2 ^ (xs.length + 1))
          have := Nat.mul_le_mul_left (2 ^ sum) this
          omega
      · intro σ _ ⟨_, hv⟩ ⟨h3, h4⟩
        rw [toNat_cons, step_ring]
        rw [hv, hs1] at h4
        cases hxv : x.eval σ
        · simp only [hxv, Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.add_zero,
            Bool.toNat_false, Nat.zero_mul, Nat.zero_add] at h4 ⊢
          exact h4
        · simp only [hxv, ite_true, Bool.toNat_true, Nat.one_mul, forall_const] at h3 h4 ⊢
          rw [toNat_drop, Nat.div_eq_zero_iff_lt (two_pow_pos _)] at h3
          rw [Nat.mod_eq_of_lt h3] at h4
          omega
      · intro σ h ⟨_, hv⟩
        rw [toNat_cons, step_ring] at h
        rw [hv, hs1]
        cases hxv : x.eval σ
        · simp only [hxv, Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.add_zero,
            Bool.toNat_false, Nat.zero_mul, Nat.zero_add, false_implies, true_and] at h ⊢
          exact h
        · simp only [hxv, ite_true, Bool.toNat_true, Nat.one_mul, forall_const] at h ⊢
          have hB : toNat σ b < 2 ^ (xs.length + 1) := by
            rw [h2n] at h
            have : 2 ^ sum * toNat σ b < 2 ^ sum * 2 ^ (xs.length + 1) := by omega
            exact Nat.lt_of_mul_lt_mul_left this
          rw [toNat_drop, Nat.div_eq_of_lt hB, Nat.mod_eq_of_lt hB]
          exact ⟨rfl, by omega⟩
      · obtain ⟨hlen, hv⟩ := h
        obtain ⟨_, hp1⟩ := hr1
        refine ⟨hlen, ?_⟩
        rw [hv, hp1, toNat_cons, step_ring, hs1]
        cases hxv : x.eval σ
        · simp only [Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.add_zero,
            Bool.toNat_false, Nat.zero_mul, Nat.zero_add]
        · simp only [ite_true, Bool.toNat_true, Nat.one_mul]
          have hB := hq.1 hxv
          rw [toNat_drop, Nat.div_eq_zero_iff_lt (two_pow_pos _)] at hB
          rw [Nat.mod_eq_of_lt hB]
          omega
    · rw [ite_neg' h0]
      have hx0 : x = Lit.const false := Classical.byContradiction h0
      refine (mulNoOverflowLoop_enc b n hbn xs (sum + 1) product s (by omega) hpl hb hx.2
        hp).weaken ?_ ?_
      · intro σ h
        rw [toNat_cons, hx0] at h
        simp only [Lit.eval_const, Bool.toNat_false, Nat.zero_add, Nat.pow_succ] at h ⊢
        rw [Nat.mul_comm (2 ^ sum) 2, ← Nat.mul_assoc, Nat.mul_comm (toNat σ xs) 2] at *
        exact h
      · intro σ hq ⟨hlen, hv⟩
        rw [toNat_cons, hx0]
        simp only [Lit.eval_const, Bool.toNat_false, Nat.zero_add, Nat.pow_succ] at hq hv ⊢
        rw [Nat.mul_comm (2 ^ sum) 2, ← Nat.mul_assoc, Nat.mul_comm (toNat σ xs) 2] at hq hv
        exact ⟨hq, hlen, hv⟩

/-- `unsigned_multiplier_no_overflow` multiplies exactly, and constrains
exactly the assignments whose product overflows. -/
theorem unsignedMultiplierNoOverflow_enc {s : P.St} {a b : Bv} (hl : a.length = b.length)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (unsignedMultiplierNoOverflow P a b s)
      (fun σ => toNat σ a * toNat σ b < 2 ^ a.length)
      (fun σ r => r.length = a.length ∧ toNat σ r = toNat σ a * toNat σ b) := by
  unfold unsignedMultiplierNoOverflow
  refine (mulNoOverflowLoop_enc P b a.length hl.symm a 0 (zeros a.length) s (by simp)
    (by simp [zeros]) hb ha (zeros_below _ _)).weaken ?_ ?_
  · intro σ h; simpa [toNat_zeros] using h
  · intro σ h ⟨hlen, hv⟩
    exact ⟨by simpa [toNat_zeros] using h, hlen, by simpa [toNat_zeros] using hv⟩

end Flattening
