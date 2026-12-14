/-
Module: The signed overflow functions

`overflow_add` and `overflow_sub` for `SIGNED`: the literal is true iff the
exact integer result lies outside `[-2^(n-1), 2^(n-1))`
(`overflowAdd_signed_enc`, `overflowSub_signed_enc`).  `adder_no_overflow`
for `SIGNED` assumes exactly that the exact result is inside the range and
then returns it (`adderNoOverflow_signed_enc`).  The subtraction is
`a + ~b + 1`, whose operand `~b` has the opposite sign bit of `b`; that is
why the sign test of `adder_no_overflow` is correct for it.
-/

import Flattening.Proof.NoOverflow

namespace Flattening

variable (P : PropIface)

/-! ## Arithmetic core -/

/-- The sign-change test of a signed addition `a + t + ci`, in terms of the
low parts (`la`, `lt`, `lr` below `h = 2^(n-1)`) and the sign bits. -/
theorem signed_add_arith (h la lt lr : Nat) (pa pt pr co ci : Bool)
    (hla : la < h) (hlt : lt < h) (hlr : lr < h)
    (hs : lr + h * pr.toNat + 2 * h * co.toNat =
      la + h * pa.toNat + (lt + h * pt.toNat) + ci.toNat) :
    (((pa == pt) && (pr != pa)) = true ↔
      ¬(-(h : Int) ≤ ((la : Int) - h * pa.toNat) + ((lt : Int) - h * pt.toNat) + ci.toNat ∧
        ((la : Int) - h * pa.toNat) + ((lt : Int) - h * pt.toNat) + ci.toNat < h)) ∧
    (-(h : Int) ≤ ((la : Int) - h * pa.toNat) + ((lt : Int) - h * pt.toNat) + ci.toNat ∧
        ((la : Int) - h * pa.toNat) + ((lt : Int) - h * pt.toNat) + ci.toNat < h →
      (lr : Int) - h * pr.toNat =
        ((la : Int) - h * pa.toNat) + ((lt : Int) - h * pt.toNat) + ci.toNat) := by
  cases pa <;> cases pt <;> cases pr <;> cases co <;> cases ci <;> simp at hs ⊢ <;> omega

theorem toInt_concat (σ : Asg) (L : Bv) (m : Lit) :
    toInt σ (L ++ [m]) = (toNat σ L : Int) - (2 : Int) ^ L.length * (m.eval σ).toNat := by
  have h := sval_concat (bits σ L) (m.eval σ)
  simp only [toInt, bits_append, toNat]
  rw [show bits σ [m] = [m.eval σ] from rfl, h]
  cases m.eval σ <;> simp

/-- The sign test of an addition of two non-empty vectors, from the relation
`adder` establishes. -/
theorem signedAdd_spec {σ : Asg} {L1 L2 L3 : Bv} {m1 m2 m3 : Lit} {co ci : Bool}
    (h2 : L2.length = L1.length) (h3 : L3.length = L1.length)
    (hv : toNat σ (L3 ++ [m3]) + 2 ^ (L1.length + 1) * co.toNat =
      toNat σ (L1 ++ [m1]) + toNat σ (L2 ++ [m2]) + ci.toNat) :
    (((m1.eval σ == m2.eval σ) && (m3.eval σ != m1.eval σ)) = true ↔
      ¬(-(2 : Int) ^ L1.length ≤ toInt σ (L1 ++ [m1]) + toInt σ (L2 ++ [m2]) + ci.toNat ∧
        toInt σ (L1 ++ [m1]) + toInt σ (L2 ++ [m2]) + ci.toNat < (2 : Int) ^ L1.length)) ∧
    (-(2 : Int) ^ L1.length ≤ toInt σ (L1 ++ [m1]) + toInt σ (L2 ++ [m2]) + ci.toNat ∧
        toInt σ (L1 ++ [m1]) + toInt σ (L2 ++ [m2]) + ci.toNat < (2 : Int) ^ L1.length →
      toInt σ (L3 ++ [m3]) = toInt σ (L1 ++ [m1]) + toInt σ (L2 ++ [m2]) + ci.toNat) := by
  have e2 : toNat σ L2 < 2 ^ L1.length := by
    have := toNat_lt σ L2; rwa [h2] at this
  have e3 : toNat σ L3 < 2 ^ L1.length := by
    have := toNat_lt σ L3; rwa [h3] at this
  have hp : 2 ^ (L1.length + 1) = 2 * 2 ^ L1.length := by
    rw [Nat.pow_succ, Nat.mul_comm]
  simp only [toNat_concat, h2, h3, hp] at hv
  have hv' : toNat σ L3 + 2 ^ L1.length * (m3.eval σ).toNat +
      2 * 2 ^ L1.length * co.toNat =
      toNat σ L1 + 2 ^ L1.length * (m1.eval σ).toNat +
        (toNat σ L2 + 2 ^ L1.length * (m2.eval σ).toNat) + ci.toNat := hv
  have := signed_add_arith (2 ^ L1.length) (toNat σ L1) (toNat σ L2) (toNat σ L3)
    (m1.eval σ) (m2.eval σ) (m3.eval σ) co ci (toNat_lt σ L1) e2 e3 hv'
  simp only [toInt_concat, h2, h3]
  push_cast at this
  exact this

/-- `toInt` is determined by its residue and the range. -/
theorem toInt_unique {σ : Asg} {L : Bv} {m : Lit} {x : Int}
    (hm : x % (2 : Int) ^ (L.length + 1) = toNat σ (L ++ [m]))
    (hlo : -(2 : Int) ^ L.length ≤ x) (hhi : x < (2 : Int) ^ L.length) :
    toInt σ (L ++ [m]) = x := by
  have := sval_unique (bs := bits σ L) (b := m.eval σ) (x := x)
    (by simpa [toNat, bits] using hm) (by simpa using hlo) (by simpa using hhi)
  simpa [toInt, bits] using this

theorem toInt_range (σ : Asg) (L : Bv) (m : Lit) :
    -(2 : Int) ^ L.length ≤ toInt σ (L ++ [m]) ∧ toInt σ (L ++ [m]) < (2 : Int) ^ L.length := by
  have := sval_range (bits σ L) (m.eval σ)
  simpa [toInt, bits] using this

theorem toInt_inverted (σ : Asg) (L : Bv) (m : Lit) :
    toInt σ (inverted (L ++ [m])) = -toInt σ (L ++ [m]) - 1 := by
  have hi : inverted (L ++ [m]) = inverted L ++ [m.not] := by simp [inverted]
  have h := toNat_inverted σ L
  rw [hi, toInt_concat, toInt_concat]
  simp only [length_inverted, Lit.eval_not]
  have h' : (toNat σ (inverted L) : Int) + toNat σ L + 1 = (2 : Int) ^ L.length := by
    exact_mod_cast h
  cases m.eval σ <;> simp <;> omega

theorem signBit_below {n : Nat} {bv : Bv} (h : HasBelow.below n bv) :
    (signBit bv).Below n := by
  rcases eq_nil_or_concat' bv with rfl | ⟨L, m, rfl⟩
  · exact Lit.below_const _ _
  · rw [signBit_concat]; rw [Bv.below_append] at h; exact h.2 m (List.mem_singleton_self m)

/-! ## `adder` with its carry -/

/-- `add(a, b)` and the sum with the carry. -/
theorem add_rel {s : P.St} {a b : Bv} (hl : a.length = b.length)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (add P a b s) (fun _ => True)
      (fun σ r => r.length = a.length ∧ ∃ co : Bool,
        toNat σ r + 2 ^ a.length * co.toNat = toNat σ a + toNat σ b) := by
  unfold add addSub
  have h := adder_enc P a b (Lit.const false) s hl ha hb trivial
  refine h.post h.below.1 ?_
  intro σ _ ⟨hlen, hv⟩
  exact ⟨hlen, _, by simpa using hv⟩

/-- The common part of the signed `overflow_add` and `adder_no_overflow`:
the sum, and the literal `sign_the_same && (sign(sum) ^ sign(a))`. -/
def signedAddCheck (a t : Bv) (ci : Bool) (s : P.St) : (Bv × Lit) × P.St :=
  let same := P.lequal (signBit a) (signBit t) s
  let sum := adder P a t (Lit.const ci) same.2
  let x := P.lxor (signBit sum.1.1) (signBit a) sum.2
  let o := P.land same.1 x.1 x.2
  ((sum.1.1, o.1), o.2)

theorem signedAddCheck_enc {s : P.St} {L1 L2 : Bv} {m1 m2 : Lit} (ci : Bool)
    (hl : L2.length = L1.length)
    (ha : HasBelow.below (P.next s) (L1 ++ [m1])) (hb : HasBelow.below (P.next s) (L2 ++ [m2])) :
    Encodes P s (signedAddCheck P (L1 ++ [m1]) (L2 ++ [m2]) ci s) (fun _ => True)
      (fun σ r => r.1.length = L1.length + 1 ∧
        (r.2.eval σ = true ↔
          ¬(-(2 : Int) ^ L1.length ≤ toInt σ (L1 ++ [m1]) + toInt σ (L2 ++ [m2]) + ci.toNat ∧
            toInt σ (L1 ++ [m1]) + toInt σ (L2 ++ [m2]) + ci.toNat < (2 : Int) ^ L1.length)) ∧
        (-(2 : Int) ^ L1.length ≤ toInt σ (L1 ++ [m1]) + toInt σ (L2 ++ [m2]) + ci.toNat ∧
            toInt σ (L1 ++ [m1]) + toInt σ (L2 ++ [m2]) + ci.toNat < (2 : Int) ^ L1.length →
          toInt σ r.1 = toInt σ (L1 ++ [m1]) + toInt σ (L2 ++ [m2]) + ci.toNat)) := by
  unfold signedAddCheck
  rw [Bv.below_append] at ha hb
  have hm1 : m1.Below (P.next s) := ha.2 m1 (List.mem_singleton_self m1)
  have hm2 : m2.Below (P.next s) := hb.2 m2 (List.mem_singleton_self m2)
  simp only [signBit_concat]
  rw [← Bv.below_append] at ha hb
  refine Encodes.bind (P.lequal_enc hm1 hm2) fun l1 b1 => ?_
  have hl' : (L1 ++ [m1]).length = (L2 ++ [m2]).length := by simp [hl]
  refine Encodes.bind (adder_enc P _ _ (Lit.const ci) _ hl' (HasBelow.mono l1 ha)
    (HasBelow.mono l1 hb) trivial) fun l2 b2 => ?_
  refine Encodes.bind (P.lxor_enc (signBit_below b2.1)
    (hm1.mono (Nat.le_trans l1 l2))) fun l3 b3 => ?_
  have eL := P.land_enc (b1.mono (Nat.le_trans l2 l3)) b3
  refine eL.post ⟨HasBelow.mono (Nat.le_trans l3 eL.next_le) b2.1, eL.below⟩ ?_
  intro σ _ eland elxor ⟨hlen, hv⟩ elequal
  generalize (adder P (L1 ++ [m1]) (L2 ++ [m2]) (Lit.const ci)
    (P.lequal m1 m2 s).2).1.1 = r at *
  generalize (adder P (L1 ++ [m1]) (L2 ++ [m2]) (Lit.const ci)
    (P.lequal m1 m2 s).2).1.2 = co at *
  obtain ⟨L3, m3, rfl⟩ := concat_of_ne_nil (a := r) (by
    intro h; rw [h] at hlen; simp at hlen)
  simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
  simp only [signBit_concat] at elxor eland
  have hs := signedAdd_spec (σ := σ) (m1 := m1) (m2 := m2) (m3 := m3) (co := co.eval σ)
    (ci := ci) hl hlen (by simpa using hv)
  refine ⟨by simp [hlen], ?_, hs.2⟩
  rw [← hs.1]
  simp only [signBit_concat]
  rw [eland, elxor, elequal]

/-- `signedAddCheck_enc` for vectors given as such. -/
theorem signedAddCheck_enc' {s : P.St} {a t : Bv} (ci : Bool) (hne : a ≠ [])
    (hl : t.length = a.length)
    (ha : HasBelow.below (P.next s) a) (ht : HasBelow.below (P.next s) t) :
    Encodes P s (signedAddCheck P a t ci s) (fun _ => True)
      (fun σ r => r.1.length = a.length ∧
        (r.2.eval σ = true ↔
          ¬(-(2 : Int) ^ (a.length - 1) ≤ toInt σ a + toInt σ t + ci.toNat ∧
            toInt σ a + toInt σ t + ci.toNat < (2 : Int) ^ (a.length - 1))) ∧
        (-(2 : Int) ^ (a.length - 1) ≤ toInt σ a + toInt σ t + ci.toNat ∧
            toInt σ a + toInt σ t + ci.toNat < (2 : Int) ^ (a.length - 1) →
          toInt σ r.1 = toInt σ a + toInt σ t + ci.toNat)) := by
  obtain ⟨L1, m1, rfl⟩ := concat_of_ne_nil hne
  obtain ⟨L2, m2, rfl⟩ := concat_of_ne_nil (a := t) (by
    intro h; rw [h] at hl; simp at hl)
  simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
  have h := signedAddCheck_enc P ci hl ha ht
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  exact h

/-- `overflow_add` for `SIGNED`: true iff the exact sum is out of range. -/
theorem overflowAdd_signed_enc {s : P.St} {a b : Bv} (hne : a ≠ []) (hl : a.length = b.length)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (overflowAdd P a b .signed s) (fun _ => True)
      (fun σ o => o.eval σ = true ↔
        ¬(-(2 : Int) ^ (a.length - 1) ≤ toInt σ a + toInt σ b ∧
          toInt σ a + toInt σ b < (2 : Int) ^ (a.length - 1))) := by
  have h := signedAddCheck_enc' P false hne hl.symm ha hb
  refine (h.post (out := (signedAddCheck P a b false s).1.2) h.below.2
    (R' := fun σ o => o.eval σ = true ↔
        ¬(-(2 : Int) ^ (a.length - 1) ≤ toInt σ a + toInt σ b ∧
          toInt σ a + toInt σ b < (2 : Int) ^ (a.length - 1))) ?_)
  intro σ _ ⟨_, hf, _⟩
  simpa using hf

/-- `adder_no_overflow` for `SIGNED`, with the exact result `a + t + ci`. -/
theorem adderNoOverflowSigned_core {s : P.St} {a t : Bv} (ci : Bool) (hne : a ≠ [])
    (hl : t.length = a.length)
    (ha : HasBelow.below (P.next s) a) (ht : HasBelow.below (P.next s) t) :
    Encodes P s ((signedAddCheck P a t ci s).1.1,
        P.lsetTo (signedAddCheck P a t ci s).1.2 false (signedAddCheck P a t ci s).2)
      (fun σ => -(2 : Int) ^ (a.length - 1) ≤ toInt σ a + toInt σ t + ci.toNat ∧
          toInt σ a + toInt σ t + ci.toNat < (2 : Int) ^ (a.length - 1))
      (fun σ r => r.length = a.length ∧ toInt σ r = toInt σ a + toInt σ t + ci.toNat) := by
  have h1 := signedAddCheck_enc' P ci hne hl ha ht
  refine Encodes.bindQ h1
    (Q₂ := fun σ => (signedAddCheck P a t ci s).1.2.eval σ = false) ?_ (fun _ _ => trivial)
    ?_ ?_ fun l1 b1 => ?_
  · intro σ σ' hag h
    rwa [← toInt_agree hag ha, ← toInt_agree hag ht]
  · intro σ _ ⟨_, hf, _⟩ hc
    refine Classical.byContradiction fun hn => ?_
    have := hf.mpr hn
    rw [hc] at this; simp at this
  · intro σ hq ⟨_, hf, _⟩
    cases hc : (signedAddCheck P a t ci s).1.2.eval σ
    · rfl
    · exact absurd hq (hf.mp hc)
  · have h2 := P.lsetTo_enc false b1.2
    refine h2.post (HasBelow.mono (by rw [P.lsetTo_next]; exact Nat.le_refl _) b1.1) ?_
    intro σ hc _ _ ⟨hlen, hf, hv⟩
    refine ⟨hlen, hv ?_⟩
    refine Classical.byContradiction fun hn => ?_
    have := hf.mpr hn
    rw [hc] at this; simp at this

/-- `adder_no_overflow` for `SIGNED` constrains exactly the assignments in
which `a ± b` is representable, and then returns it.  For the subtraction
the adder adds `~b` with carry-in 1, and the sign test is applied to `~b`. -/
theorem adderNoOverflow_signed_enc {s : P.St} {a b : Bv} (subtract : Bool) (hne : a ≠ [])
    (hl : a.length = b.length)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (adderNoOverflow P a b subtract .signed s)
      (fun σ => -(2 : Int) ^ (a.length - 1) ≤
          toInt σ a + (if subtract then -toInt σ b else toInt σ b) ∧
        toInt σ a + (if subtract then -toInt σ b else toInt σ b) < (2 : Int) ^ (a.length - 1))
      (fun σ r => r.length = a.length ∧
        toInt σ r = toInt σ a + (if subtract then -toInt σ b else toInt σ b)) := by
  unfold adderNoOverflow
  cases subtract with
  | false =>
    refine (adderNoOverflowSigned_core P false hne hl.symm ha hb).weaken ?_ ?_
    · intro σ h; simpa using h
    · intro σ hq ⟨hlen, hv⟩
      exact ⟨by simpa using hq, hlen, by simpa using hv⟩
  | true =>
    obtain ⟨L2, m2, rfl⟩ := concat_of_ne_nil (a := b) (by
      intro h; rw [h] at hl
      exact hne (List.length_eq_zero_iff.mp hl))
    have e := adderNoOverflowSigned_core P true hne (by simp [hl])
      ha (below_inverted hb)
    refine e.weaken ?_ ?_
    · intro σ h
      rw [toInt_inverted]
      simp only [ite_true] at h
      simp only [Bool.toNat_true]
      constructor <;> omega
    · intro σ hq ⟨hlen, hv⟩
      rw [toInt_inverted] at hq hv
      simp only [Bool.toNat_true] at hq hv
      refine ⟨?_, hlen, ?_⟩
      · simp only [ite_true]; constructor <;> omega
      · simp only [ite_true]; omega

/-! ## `overflow_sub` -/

/-- `-2^(n-1)` is `INT_MIN`: the sign bit alone. -/
theorem toInt_eq_min_iff (σ : Asg) (L : Bv) (m : Lit) :
    toInt σ (L ++ [m]) = -(2 : Int) ^ L.length ↔ toNat σ (L ++ [m]) = 2 ^ L.length := by
  rw [isMin_iff, toInt_concat]
  have h := toNat_lt σ L
  have h2 : (0 : Int) < 2 ^ L.length := by
    have := two_pow_pos L.length; exact_mod_cast this
  cases m.eval σ <;> simp <;> omega

/-- `negate` negates, when the operand is not `INT_MIN`. -/
theorem toInt_negate {σ : Asg} {L : Bv} {m : Lit} {r : Bv}
    (hr : NegRel σ (L ++ [m]) r) (hne : toNat σ (L ++ [m]) ≠ 2 ^ L.length) :
    toInt σ r = -toInt σ (L ++ [m]) := by
  obtain ⟨hlen, hv⟩ := hr
  obtain ⟨L', m', rfl⟩ := concat_of_ne_nil (a := r) (by
    intro h; rw [h] at hlen; simp at hlen)
  simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
  have hrg := toInt_range σ L m
  have hne' := mt (toInt_eq_min_iff σ L m).mp hne
  have hL : (L ++ [m]).length = L.length + 1 := by simp
  rw [hL] at hv
  apply toInt_unique
  · rw [hv, hlen]
    have he := toInt_emod σ (L ++ [m])
    have hk := Int.emod_add_mul_ediv (toInt σ (L ++ [m])) ((2 : Int) ^ (L.length + 1))
    rw [hL] at he
    generalize toInt σ (L ++ [m]) / (2 : Int) ^ (L.length + 1) = k at hk
    have : -toInt σ (L ++ [m]) =
        -(toNat σ (L ++ [m]) : Int) + (2 : Int) ^ (L.length + 1) * (-k) := by
      rw [he] at hk
      rw [Int.mul_neg]; omega
    rw [this, Int.add_mul_emod_self_left]
  · rw [hlen]; have := hrg.2; omega
  · rw [hlen]; omega

theorem toInt_lt_zero_iff (σ : Asg) (L : Bv) (m : Lit) :
    toInt σ (L ++ [m]) < 0 ↔ m.eval σ = true := by
  rw [toInt_concat]
  have h : (toNat σ L : Int) < 2 ^ L.length := by exact_mod_cast toNat_lt σ L
  cases m.eval σ <;> simp <;> omega

/-- `overflow_sub` for `SIGNED`: true iff the exact difference is out of
range, including when `b` is `INT_MIN`. -/
theorem overflowSub_signed_enc {s : P.St} {a b : Bv} (hne : a ≠ []) (hl : a.length = b.length)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (overflowSub P a b .signed s) (fun _ => True)
      (fun σ o => o.eval σ = true ↔
        ¬(-(2 : Int) ^ (a.length - 1) ≤ toInt σ a - toInt σ b ∧
          toInt σ a - toInt σ b < (2 : Int) ^ (a.length - 1))) := by
  obtain ⟨L2, m2, rfl⟩ := concat_of_ne_nil (a := b) (by
    intro h; rw [h] at hl
    exact hne (List.length_eq_zero_iff.mp hl))
  obtain ⟨L1, m1, rfl⟩ := concat_of_ne_nil hne
  simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
  unfold overflowSub
  dsimp only
  simp only [signBit_concat]
  have hm1 : m1.Below (P.next s) := by
    rw [Bv.below_append] at ha; exact ha.2 m1 (List.mem_singleton_self m1)
  refine Encodes.bind (isIntMin_enc P hb) fun l1 b1 => ?_
  refine Encodes.bind (negate_enc P (HasBelow.mono l1 hb)) fun l2 b2 => ?_
  have hlen : (L1 ++ [m1]).length = (negate P (L2 ++ [m2]) (isIntMin P (L2 ++ [m2]) s).2).1.length := by
    rw [negate_length]; simp [hl]
  refine Encodes.bind (overflowAdd_signed_enc P hne hlen
    (HasBelow.mono (Nat.le_trans l1 l2) ha) b2) fun l3 b3 => ?_
  refine (P.lselect_enc (b1.mono (Nat.le_trans l2 l3))
    (Lit.below_not.mpr (hm1.mono (Nat.le_trans l1 (Nat.le_trans l2 l3)))) b3).mono ?_
  intro σ _ esel eoa eneg eint
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at eoa ⊢
  have hlt := toNat_lt σ L1
  have hR1 := toInt_range σ L1 m1
  have hR2 := toInt_range σ L2 m2
  have hneg1 := toInt_lt_zero_iff σ L1 m1
  rw [esel]
  by_cases hm : toNat σ (L2 ++ [m2]) = 2 ^ L2.length
  · have hi : (isIntMin P (L2 ++ [m2]) s).1.eval σ = true := by rw [eint]; simpa using hm
    have hb2 := (toInt_eq_min_iff σ L2 m2).mpr hm
    rw [hi]
    simp only [ite_true, Lit.eval_not]
    have : toInt σ (L1 ++ [m1]) < 0 ↔ m1.eval σ = true := hneg1
    have hh : (2 : Int) ^ L1.length = 2 ^ L2.length := by rw [hl]
    cases hv : m1.eval σ <;> simp [hv] at this ⊢ <;> omega
  · have hi : (isIntMin P (L2 ++ [m2]) s).1.eval σ = false := by rw [eint]; simpa using hm
    have hn := toInt_negate eneg hm
    rw [hi]
    simp only [Bool.false_eq_true, ite_false]
    rw [eoa, hn]
    have hh : (2 : Int) ^ L1.length = 2 ^ L2.length := by rw [hl]
    constructor <;> intro h <;> omega

end Flattening
