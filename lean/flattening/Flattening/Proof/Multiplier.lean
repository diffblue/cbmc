/-
Module: Multipliers

`unsignedMultiplier_enc`: `unsigned_multiplier` computes the product
modulo `2^n`, for every width, including the negated-constant trick (whose
termination is `mulMeasure_dec`).  `signedMultiplier_enc`: so does
`signed_multiplier`, which in two's complement is the same residue.
-/

import Flattening.Proof.Shift
import Flattening.Impl.Multiplier

namespace Flattening

variable (P : PropIface)

/-! ## Residues -/

theorem Int.neg_emod_emod (a m : Int) : (-(a % m)) % m = (-a) % m := by
  rw [Int.emod_def a m]
  have : -(a - m * (a / m)) = -a + m * (a / m) := by omega
  rw [this, Int.add_mul_emod_self_left]

theorem Int.emod_mul_emod (a b m : Int) : (a % m * b) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

theorem neg_mul_neg_mod {X Y M N R O : Int} (hN : N = (-X) % M) (hR : R = (N * Y) % M)
    (hO : O = (-R) % M) : O = (X * Y) % M := by
  rw [hO, hR, Int.neg_emod_emod, ← Int.neg_mul, ← Int.emod_mul_emod, hN, Int.neg_emod_emod,
    Int.neg_neg, Int.emod_mul_emod]

theorem Nat.add_mod_congr {a b c d m : Nat} (h1 : a % m = c % m) (h2 : b % m = d % m) :
    (a + b) % m = (c + d) % m := by
  rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

/-! ## Partial products -/

theorem landEach_enc (x : Lit) : ∀ (ys : Bv) (s : P.St),
    x.Below (P.next s) → HasBelow.below (P.next s) ys →
    Encodes P s (landEach P x ys s) (fun _ => True)
      (fun σ r => r.length = ys.length ∧
        toNat σ r = if x.eval σ then toNat σ ys else 0)
  | [], s, hx, _ => Encodes.pure (Bv.below_nil _) fun σ => by simp
  | y :: ys, s, hx, hy => by
    rw [Bv.below_cons] at hy
    simp only [landEach]
    refine Encodes.bind (P.land_enc hy.1 hx) fun l1 b1 => ?_
    refine Encodes.bind (landEach_enc x ys _ (hx.mono l1) (HasBelow.mono l1 hy.2))
      fun l2 b2 => ?_
    refine Encodes.pure (Bv.below_cons.mpr ⟨b1.mono l2, b2⟩) fun σ ⟨hlen, hv⟩ e => ?_
    refine ⟨by simp [hlen], ?_⟩
    simp only [toNat_cons, hv, e]
    cases x.eval σ <;> cases y.eval σ <;> simp

/-- A list of naturals, summed. -/
def natSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + natSum xs

theorem partialProducts_enc (b : Bv) (n : Nat) (hbn : b.length = n) :
    ∀ (xs : Bv) (bit : Nat) (s : P.St), bit + xs.length = n →
    HasBelow.below (P.next s) b → HasBelow.below (P.next s) xs →
    Encodes P s (partialProducts P b xs bit s) (fun _ => True)
      (fun σ pps => (∀ pp ∈ pps, pp.length = n) ∧
        natSum (pps.map (toNat σ)) % 2 ^ n = toNat σ xs * 2 ^ bit * toNat σ b % 2 ^ n)
  | [], bit, s, _, _, _ => Encodes.pure (HasBelow.list_nil _) fun σ => by simp [natSum]
  | x :: xs, bit, s, hn, hb, hx => by
    rw [Bv.below_cons] at hx
    simp only [List.length_cons] at hn
    simp only [partialProducts]
    by_cases h0 : x = Lit.const false
    · rw [ite_pos' h0]
      refine (partialProducts_enc b n hbn xs (bit + 1) s (by omega) hb hx.2).mono ?_
      intro σ _ ⟨hl, hv⟩
      refine ⟨hl, ?_⟩
      rw [hv, h0, toNat_cons, Nat.pow_succ]
      simp only [Lit.eval_const, Bool.toNat_false, Nat.zero_add]
      congr 1
      rw [Nat.mul_comm (2 ^ bit) 2, ← Nat.mul_assoc, Nat.mul_comm (toNat σ xs) 2]
    · rw [ite_neg' h0]
      refine Encodes.bind (landEach_enc P x (b.take (xs.length + 1)) s hx.1
        (fun l hl => hb l (List.mem_of_mem_take hl))) fun l1 b1 => ?_
      refine Encodes.bind (partialProducts_enc b n hbn xs (bit + 1) _ (by omega)
        (HasBelow.mono l1 hb) (HasBelow.mono l1 hx.2)) fun l2 b2 => ?_
      refine Encodes.pure (HasBelow.list_cons.mpr
        ⟨Bv.below_append.mpr ⟨(by intro l hl; rw [zeros, List.mem_replicate] at hl; rw [hl.2]; trivial),
          HasBelow.mono l2 b1⟩, b2⟩) ?_
      intro σ ⟨hl, hv⟩ ⟨hl1, hv1⟩
      refine ⟨?_, ?_⟩
      · intro pp hpp
        rcases List.mem_cons.mp hpp with h | h
        · subst h; simp [zeros, hl1, hbn]; omega
        · exact hl pp h
      · simp only [List.map_cons, natSum]
        have hsplit : 2 ^ n = 2 ^ bit * 2 ^ (xs.length + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hpp : toNat σ (zeros bit ++ (landEach P x (b.take (xs.length + 1)) s).1) % 2 ^ n =
            (x.eval σ).toNat * 2 ^ bit * toNat σ b % 2 ^ n := by
          rw [toNat_append, toNat_zeros, hv1, toNat_take]
          simp only [zeros, List.length_replicate, Nat.zero_add]
          cases x.eval σ with
          | false => simp
          | true =>
            simp only [ite_true, Bool.toNat_true, Nat.one_mul]
            rw [hsplit, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
        rw [Nat.add_mod_congr hpp hv, toNat_cons, Nat.pow_succ]
        congr 1
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm 2 (toNat σ xs), Nat.mul_assoc (toNat σ xs) 2,
          Nat.mul_comm 2 (2 ^ bit)]

theorem sumProducts_enc (n : Nat) : ∀ (acc : Bv) (pps : List Bv) (s : P.St),
    acc.length = n → (∀ pp ∈ pps, pp.length = n) →
    HasBelow.below (P.next s) acc → HasBelow.below (P.next s) pps →
    Encodes P s (sumProducts P acc pps s) (fun _ => True)
      (fun σ r => r.length = n ∧
        toNat σ r = (toNat σ acc + natSum (pps.map (toNat σ))) % 2 ^ n)
  | acc, [], s, hl, _, ha, _ => Encodes.pure ha fun σ => ⟨hl, by
      have := toNat_lt σ acc; rw [hl] at this; simp [natSum, Nat.mod_eq_of_lt this]⟩
  | acc, pp :: pps, s, hl, hpl, ha, hp => by
    rw [HasBelow.list_cons] at hp
    simp only [sumProducts]
    have hlp : acc.length = pp.length := by rw [hl, hpl pp (List.mem_cons_self ..)]
    refine Encodes.bind (addSub_enc P false hlp ha hp.1) fun l1 b1 => ?_
    have hlen : (add P acc pp s).1.length = n := by
      rw [add, addSub_length P _ _ _ _ hlp, hl]
    refine (sumProducts_enc n _ pps _ hlen (fun q hq => hpl q (List.mem_cons_of_mem _ hq)) b1
      (HasBelow.mono l1 hp.2)).mono ?_
    intro σ _ ⟨hl2, hv⟩ ⟨_, hadd⟩
    refine ⟨hl2, ?_⟩
    rw [hv]
    simp only [Bool.false_eq_true, ite_false] at hadd
    rw [hl] at hadd
    have hadd' : toNat σ (add P acc pp s).1 = (toNat σ acc + toNat σ pp) % 2 ^ n := by
      have h2 : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by norm_cast
      rw [← h2, ← Int.natCast_add, ← Int.natCast_emod] at hadd
      exact_mod_cast hadd
    have hm : ∀ X Y m : Nat, (X % m + Y) % m = (X + Y) % m := by
      intro X Y m; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hadd', hm]
    simp only [List.map_cons, natSum, Nat.add_assoc]

theorem landEach_length (x : Lit) : ∀ (ys : Bv) (s : P.St), (landEach P x ys s).1.length = ys.length
  | [], _ => rfl
  | y :: ys, s => by simp only [landEach, List.length_cons, landEach_length x ys]

theorem partialProducts_length (b : Bv) (n : Nat) (hbn : b.length = n) :
    ∀ (xs : Bv) (bit : Nat) (s : P.St), bit + xs.length = n →
      ∀ pp ∈ (partialProducts P b xs bit s).1, pp.length = n
  | [], _, _, _ => by simp [partialProducts]
  | x :: xs, bit, s, hn => by
    simp only [List.length_cons] at hn
    simp only [partialProducts]
    by_cases h0 : x = Lit.const false
    · rw [ite_pos' h0]; exact partialProducts_length b n hbn xs (bit + 1) s (by omega)
    · rw [ite_neg' h0]
      intro pp hpp
      rcases List.mem_cons.mp hpp with h | h
      · subst h; simp [zeros, landEach_length, hbn]; omega
      · exact partialProducts_length b n hbn xs (bit + 1) _ (by omega) pp h

/-- What a multiplier computes: the product, modulo `2^n`. -/
def MulRel (σ : Asg) (a b r : Bv) : Prop :=
  r.length = a.length ∧ toNat σ r = toNat σ a * toNat σ b % 2 ^ a.length

theorem plainMultiplier_enc {s : P.St} {a b : Bv} (hl : a.length = b.length)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (plainMultiplier P a b s) (fun _ => True) (fun σ r => MulRel σ a b r) := by
  unfold plainMultiplier
  refine Encodes.bind (partialProducts_enc P b a.length hl.symm a 0 s (by simp) hb ha)
    fun l1 b1 => ?_
  dsimp only
  split
  · next heq =>
    refine Encodes.pure (fun l hl => by rw [zeros, List.mem_replicate] at hl; rw [hl.2]; trivial)
      fun σ ⟨_, hv⟩ => ?_
    rw [heq] at hv
    simp only [List.map_nil, natSum, Nat.zero_mod, Nat.pow_zero, Nat.mul_one] at hv
    refine ⟨by simp [zeros], ?_⟩
    rw [toNat_zeros, ← hv]
  · next pp rest heq =>
    rw [heq] at b1
    rw [HasBelow.list_cons] at b1
    have hlens : ∀ q ∈ pp :: rest, q.length = a.length := by
      rw [← heq]; exact partialProducts_length P b a.length hl.symm a 0 s (by simp)
    refine (sumProducts_enc P a.length pp rest _ (hlens pp (List.mem_cons_self ..))
      (fun q hq => hlens q (List.mem_cons_of_mem _ hq)) b1.1 b1.2).mono ?_
    intro σ _ ⟨hlen, hv⟩ ⟨_, hpp⟩
    rw [heq] at hpp
    refine ⟨hlen, ?_⟩
    rw [hv]
    simp only [List.map_cons, natSum, Nat.pow_zero, Nat.mul_one] at hpp
    exact hpp

theorem natCast_mod_pow (x n : Nat) : ((x % 2 ^ n : Nat) : Int) = (x : Int) % (2 : Int) ^ n := by
  rw [Int.natCast_emod]; norm_cast

theorem unsignedMultiplier_enc : ∀ (m : Nat) (a b : Bv) (s : P.St), mulMeasure a b = m →
    a.length = b.length → HasBelow.below (P.next s) a → HasBelow.below (P.next s) b →
    Encodes P s (unsignedMultiplier P a b s) (fun _ => True) (fun σ r => MulRel σ a b r) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro a b s hm hl ha hb
  rw [unsignedMultiplier]
  dsimp only
  -- the operands after the swap
  have hxy : ∀ σ, toNat σ (if isConstant b = true then b else a) *
      toNat σ (if isConstant b = true then a else b) = toNat σ a * toNat σ b := by
    intro σ; split <;> simp [Nat.mul_comm]
  have hxl : (if isConstant b = true then b else a).length = a.length := by split <;> simp [hl]
  have hyl : (if isConstant b = true then a else b).length = a.length := by split <;> simp [hl]
  have hxb : HasBelow.below (P.next s) (if isConstant b = true then b else a) := by
    split <;> assumption
  have hyb : HasBelow.below (P.next s) (if isConstant b = true then a else b) := by
    split <;> assumption
  have hxm : mulMeasure a b = ones (if isConstant b = true then b else a) := by
    unfold mulMeasure; split <;> rfl
  generalize (if isConstant b = true then b else a) = x at hxy hxl hxb hxm ⊢
  generalize (if isConstant b = true then a else b) = y at hxy hyl hyb ⊢
  have hfin : ∀ σ r, MulRel σ x y r → MulRel σ a b r := by
    intro σ r ⟨h1, h2⟩; exact ⟨h1.trans hxl, by rw [h2, hxy, hxl]⟩
  split
  · next hcy =>
    refine Encodes.bind (negate_enc P hxb) fun l1 b1 => ?_
    split
    · next hlt =>
      have hnm : mulMeasure (negate P x s).1 y = ones (negate P x s).1 := by
        unfold mulMeasure; rw [hcy.2]; rfl
      have hlt' : mulMeasure (negate P x s).1 y < m := by rw [hnm, ← hm, hxm]; omega
      refine Encodes.bind (ih _ hlt' (negate P x s).1 y _ rfl
        (by rw [negate_length, hxl, hyl]) b1 (HasBelow.mono l1 hyb)) fun l2 b2 => ?_
      refine (negate_enc P b2).mono ?_
      intro σ _ ⟨hlo, hvo⟩ ⟨hlr, hvr⟩ ⟨_, hvn⟩
      apply hfin
      have hw : (negate P x s).1.length = x.length := negate_length P x s
      refine ⟨by rw [hlo, hlr, hw], ?_⟩
      rw [hlr, hw] at hvo
      rw [hw] at hvr
      have hvr' : (toNat σ (unsignedMultiplier P (negate P x s).1 y (negate P x s).2).1 : Int) =
          ((toNat σ (negate P x s).1 : Int) * toNat σ y) % (2 : Int) ^ x.length := by
        rw [hvr, natCast_mod_pow]; push_cast; rfl
      have := neg_mul_neg_mod hvn hvr' hvo
      rw [← Int.natCast_mul, ← natCast_mod_pow] at this
      exact_mod_cast this
    · exact (plainMultiplier_enc P (by rw [hxl, hyl]) (HasBelow.mono l1 hxb)
        (HasBelow.mono l1 hyb)).mono fun σ _ h _ => hfin σ _ h
  · exact (plainMultiplier_enc P (by rw [hxl, hyl]) hxb hyb).mono fun σ _ h => hfin σ _ h

theorem condNegate_length (a : Bv) (c : Lit) (s : P.St) :
    (condNegate P a c s).1.length = a.length := by
  unfold condNegate
  rw [select_length P _ _ _ _ (negate_length P a s), negate_length]

/-- `(-(u * v)) mod M` through residues. -/
theorem Int.neg_mul_res (u v M : Int) : (-(u % M * (v % M))) % M = (-(u * v)) % M := by
  rw [← Int.neg_emod_emod, ← Int.mul_emod, Int.neg_emod_emod]

/-- Conditional negation of both factors and of the product cancels,
modulo `M`. -/
theorem condNeg_mul {A B N0 N1 R O M : Int} (c0 c1 : Bool)
    (h0 : N0 = (if c0 then -A else A) % M) (h1 : N1 = (if c1 then -B else B) % M)
    (hR : R = (N0 * N1) % M) (hO : O = (if xor c0 c1 then -R else R) % M) :
    O = (A * B) % M := by
  subst h0 h1 hR hO
  cases c0 <;> cases c1 <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false,
    Bool.not_true, ite_true, ite_false, Bool.false_eq_true]
  · rw [Int.emod_emod, ← Int.mul_emod]
  · rw [Int.neg_emod_emod, Int.neg_mul_res, ← Int.mul_neg, Int.neg_neg]
  · rw [Int.neg_emod_emod, Int.neg_mul_res, ← Int.neg_mul, Int.neg_neg]
  · rw [Int.emod_emod, ← Int.mul_emod, Int.neg_mul_neg]

theorem signedMultiplier_enc {s : P.St} {a b : Bv} (hl : a.length = b.length)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (signedMultiplier P a b s) (fun _ => True) (fun σ r => MulRel σ a b r) := by
  unfold signedMultiplier
  by_cases h0 : a = [] ∨ b = []
  · rw [ite_pos' h0]
    refine Encodes.pure (Bv.below_nil _) fun σ => ?_
    have : a = [] := by
      rcases h0 with h | h
      · exact h
      · rw [h] at hl; exact List.length_eq_zero_iff.mp hl
    subst this; simp [MulRel]
  · rw [ite_neg' h0]
    have hane : a ≠ [] := fun h => h0 (Or.inl h)
    have hbne : b ≠ [] := fun h => h0 (Or.inr h)
    have hsa : (signBit a).Below (P.next s) := by
      obtain ⟨L, m, rfl⟩ := concat_of_ne_nil hane
      rw [signBit_concat]; rw [Bv.below_append] at ha; exact ha.2 m (List.mem_singleton_self _)
    have hsb : (signBit b).Below (P.next s) := by
      obtain ⟨L, m, rfl⟩ := concat_of_ne_nil hbne
      rw [signBit_concat]; rw [Bv.below_append] at hb; exact hb.2 m (List.mem_singleton_self _)
    refine Encodes.bind (condNegate_enc P ha hsa) fun l1 b1 => ?_
    refine Encodes.bind (condNegate_enc P (HasBelow.mono l1 hb) (hsb.mono l1)) fun l2 b2 => ?_
    refine Encodes.bind (unsignedMultiplier_enc P _ _ _ _ rfl
      (by rw [condNegate_length, condNegate_length, hl]) (HasBelow.mono l2 b1) b2)
      fun l3 b3 => ?_
    refine Encodes.bind (P.lxor_enc (hsa.mono (by omega)) (hsb.mono (by omega)))
      fun l4 b4 => ?_
    refine (condNegate_enc P (HasBelow.mono l4 b3) b4).mono ?_
    intro σ _ ⟨hlo, hvo⟩ e4 ⟨hlr, hvr⟩ ⟨hl1, hv1⟩ ⟨hl0, hv0⟩
    rw [condNegate_length] at hlr
    refine ⟨by rw [hlo, hlr], ?_⟩
    rw [hlr, e4] at hvo
    rw [condNegate_length] at hvr
    rw [← hl] at hv1
    have hvr' : (toNat σ (unsignedMultiplier P (condNegate P a (signBit a) s).1
        (condNegate P b (signBit b) (condNegate P a (signBit a) s).2).1
        (condNegate P b (signBit b) (condNegate P a (signBit a) s).2).2).1 : Int) =
        ((toNat σ (condNegate P a (signBit a) s).1 : Int) *
          toNat σ (condNegate P b (signBit b) (condNegate P a (signBit a) s).2).1) %
          (2 : Int) ^ a.length := by
      rw [hvr, natCast_mod_pow]; push_cast; rfl
    have := condNeg_mul _ _ hv0 hv1 hvr' hvo
    rw [← Int.natCast_mul, ← natCast_mod_pow] at this
    exact_mod_cast this

end Flattening
