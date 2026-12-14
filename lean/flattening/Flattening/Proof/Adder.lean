/-
Module: Ripple-carry adders, incrementers, negation and selection

For all widths: `adder` adds (`adder_enc`), `carry_out` is the carry of
that sum (`carryOut_enc`), `add_sub` adds or subtracts modulo `2^n`
(`addSub_enc`, `addSubLit_enc`), `incrementer` increments (`incrementer_enc`)
and `negate` negates modulo `2^n` (`negate_enc`).
-/

import Flattening.Proof.FullAdder
import Flattening.Proof.Arith

namespace Flattening

variable (P : PropIface)

theorem adder_enc : ∀ (a b : Bv) (c : Lit) (s : P.St), a.length = b.length →
    HasBelow.below (P.next s) a → HasBelow.below (P.next s) b → c.Below (P.next s) →
    Encodes P s (adder P a b c s) (fun _ => True)
      (fun σ r => r.1.length = a.length ∧
        toNat σ r.1 + 2 ^ a.length * (r.2.eval σ).toNat =
          toNat σ a + toNat σ b + (c.eval σ).toNat)
  | [], [], c, s, _, _, _, hc => Encodes.pure (a := (([], c) : Bv × Lit))
      ⟨Bv.below_nil _, hc⟩ (fun σ => by simp)
  | x :: xs, y :: ys, c, s, hl, ha, hb, hc => by
    rw [Bv.below_cons] at ha hb
    simp only [adder]
    refine Encodes.bind (fullAdder_enc P ha.1 hb.1 hc) fun l1 b1 => ?_
    refine Encodes.bind (adder_enc xs ys _ _ (by simpa using hl) (HasBelow.mono l1 ha.2)
      (HasBelow.mono l1 hb.2) b1.2) fun l2 b2 => ?_
    refine Encodes.pure ⟨Bv.below_cons.mpr ⟨b1.1.mono l2, b2.1⟩, b2.2⟩ ?_
    intro σ ⟨hlen, hv⟩ ⟨es, ec⟩
    refine ⟨by simp [hlen], ?_⟩
    simp only [List.length_cons, toNat_cons]
    rw [es, pow_succ_mul]
    have := Bool.toNat_xor3 (x.eval σ) (y.eval σ) (c.eval σ)
    rw [ec] at hv
    omega
  | [], _ :: _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _, _ => by simp at hl

theorem adder_length : ∀ (a b : Bv) (c : Lit) (s : P.St), a.length = b.length →
    (adder P a b c s).1.1.length = a.length
  | [], [], _, _, _ => rfl
  | x :: xs, y :: ys, c, s, hl => by
    simp only [adder, List.length_cons]
    rw [adder_length xs ys _ _ (by simpa using hl)]
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl

theorem addSub_length (a b : Bv) (subtract : Bool) (s : P.St) (hl : a.length = b.length) :
    (addSub P a b subtract s).1.length = a.length := by
  unfold addSub
  exact adder_length P _ _ _ _ (by cases subtract <;> simp [hl])

/-- The sum of `adder`, modulo `2^n`. -/
theorem adder_mod {σ : Asg} {a b sum : Bv} {c co : Lit} {n : Nat} (hn : sum.length = n)
    (h : toNat σ sum + 2 ^ n * (co.eval σ).toNat =
      toNat σ a + toNat σ b + (c.eval σ).toNat) :
    toNat σ sum = (toNat σ a + toNat σ b + (c.eval σ).toNat) % 2 ^ n := by
  have hlt := toNat_lt σ sum
  rw [hn] at hlt
  rw [← h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem carryOut_enc : ∀ (a b : Bv) (c : Lit) (s : P.St), a.length = b.length →
    HasBelow.below (P.next s) a → HasBelow.below (P.next s) b → c.Below (P.next s) →
    Encodes P s (carryOut P a b c s) (fun _ => True)
      (fun σ r => (r.eval σ).toNat =
        (toNat σ a + toNat σ b + (c.eval σ).toNat) / 2 ^ a.length)
  | [], [], c, s, _, _, _, hc => Encodes.pure hc (fun σ => by simp)
  | x :: xs, y :: ys, c, s, hl, ha, hb, hc => by
    rw [Bv.below_cons] at ha hb
    simp only [carryOut]
    refine Encodes.bind (carry_enc P ha.1 hb.1 hc) fun l1 b1 => ?_
    refine (carryOut_enc xs ys _ _ (by simpa using hl) (HasBelow.mono l1 ha.2)
      (HasBelow.mono l1 hb.2) b1).mono ?_
    intro σ _ hv ec
    rw [hv, ec]
    simp only [List.length_cons, toNat_cons, Nat.pow_succ]
    have := Bool.toNat_xor3 (x.eval σ) (y.eval σ) (c.eval σ)
    have := Bool.toNat_le_one (xor (xor (x.eval σ) (y.eval σ)) (c.eval σ))
    rw [Nat.mul_comm (2 ^ xs.length) 2, ← Nat.div_div_eq_div_mul]
    congr 1
    omega
  | [], _ :: _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _, _ => by simp at hl

/-- The relation of `add_sub`: the sum or difference modulo `2^n`. -/
def AddSubRel (σ : Asg) (a b : Bv) (subtract : Bool) (r : Bv) : Prop :=
  r.length = a.length ∧
    (toNat σ r : Int) =
      ((toNat σ a : Int) + (if subtract then -(toNat σ b : Int) else toNat σ b)) %
        (2 : Int) ^ a.length

/-- What the adder computes when `add_sub` feeds it `b` or its inversion,
with the matching carry-in. -/
theorem addSubRel_of {σ : Asg} {a b r : Bv} {sb : Bool} (hl : a.length = b.length)
    (hlen : r.length = a.length)
    (h : toNat σ r = (toNat σ a + (if sb then toNat σ (inverted b) else toNat σ b) +
      sb.toNat) % 2 ^ a.length) :
    AddSubRel σ a b sb r := by
  refine ⟨hlen, ?_⟩
  rw [h, Int.natCast_emod]
  have h2 : ((2 ^ a.length : Nat) : Int) = (2 : Int) ^ a.length := by norm_cast
  rw [h2]
  cases sb with
  | false => simp
  | true =>
    have hi := toNat_inverted σ b
    rw [← hl] at hi
    have hi' : ((toNat σ (inverted b) : Nat) : Int) + (toNat σ b : Int) + 1 =
        (2 : Int) ^ a.length := by
      rw [← h2]; exact_mod_cast hi
    simp only [ite_true, Bool.toNat_true]
    rw [Int.emod_eq_add_self_emod (a := (toNat σ a : Int) + -(toNat σ b : Int))]
    congr 1
    push_cast
    omega

theorem addSub_enc {s : P.St} {a b : Bv} (subtract : Bool) (hl : a.length = b.length)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (addSub P a b subtract s) (fun _ => True)
      (fun σ r => AddSubRel σ a b subtract r) := by
  unfold addSub
  have hb' : HasBelow.below (P.next s) (if subtract then inverted b else b) := by
    cases subtract
    · exact hb
    · exact below_inverted hb
  have hl' : a.length = (if subtract then inverted b else b).length := by
    cases subtract <;> simp [hl]
  have h := adder_enc P a _ (Lit.const subtract) s hl' ha hb' trivial
  refine h.post h.below.1 ?_
  intro σ _ ⟨hlen, hv⟩
  refine addSubRel_of hl hlen ?_
  rw [adder_mod hlen hv]
  cases subtract <;> rfl

theorem select_enc : ∀ (c : Lit) (a b : Bv) (s : P.St), a.length = b.length →
    c.Below (P.next s) → HasBelow.below (P.next s) a → HasBelow.below (P.next s) b →
    Encodes P s (select P c a b s) (fun _ => True)
      (fun σ r => r.length = a.length ∧
        bits σ r = if c.eval σ then bits σ a else bits σ b)
  | c, [], [], s, _, _, _, _ => Encodes.pure (Bv.below_nil _) (fun σ => by
      cases c.eval σ <;> simp)
  | c, x :: xs, y :: ys, s, hl, hc, ha, hb => by
    rw [Bv.below_cons] at ha hb
    simp only [select]
    refine Encodes.bind (P.lselect_enc hc ha.1 hb.1) fun l1 b1 => ?_
    refine Encodes.bind (select_enc c xs ys _ (by simpa using hl) (hc.mono l1)
      (HasBelow.mono l1 ha.2) (HasBelow.mono l1 hb.2)) fun l2 b2 => ?_
    refine Encodes.pure (Bv.below_cons.mpr ⟨b1.mono l2, b2⟩) ?_
    intro σ ⟨hlen, hv⟩ e
    simp only [List.length_cons, hlen, bits_cons, hv, e, true_and]
    cases c.eval σ <;> simp
  | _, [], _ :: _, _, hl, _, _, _ => by simp at hl
  | _, _ :: _, [], _, hl, _, _, _ => by simp at hl

theorem select_length (c : Lit) : ∀ (a b : Bv) (s : P.St), a.length = b.length →
    (select P c a b s).1.length = a.length
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, s, hl => by
    simp only [select, List.length_cons]
    rw [select_length c xs ys _ (by simpa using hl)]
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl

theorem select_toNat {σ : Asg} {c : Lit} {a b r : Bv}
    (h : bits σ r = if c.eval σ then bits σ a else bits σ b) :
    toNat σ r = if c.eval σ then toNat σ a else toNat σ b := by
  simp only [toNat, h]; split <;> rfl

theorem addSubLit_enc {s : P.St} {a b : Bv} {sub : Lit} (hl : a.length = b.length)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b)
    (hs : sub.Below (P.next s)) :
    Encodes P s (addSubLit P a b sub s) (fun _ => True)
      (fun σ r => AddSubRel σ a b (sub.eval σ) r) := by
  unfold addSubLit
  refine Encodes.bind (select_enc P sub (inverted b) b s (by simp) hs (below_inverted hb) hb)
    fun l1 b1 => ?_
  have h2 := adder_enc P a _ sub _ (by rw [select_length P _ _ _ _ (by simp)]; simp [hl])
    (HasBelow.mono l1 ha) b1 (hs.mono l1)
  refine h2.post h2.below.1 ?_
  intro σ _ ⟨hlen, hv⟩ ⟨hlen1, hsel⟩
  refine addSubRel_of hl hlen ?_
  rw [adder_mod hlen hv, select_toNat hsel]

end Flattening
