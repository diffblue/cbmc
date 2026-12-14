/-
Module: `full_adder` and `carry`

Both encodings, for every value of `has_set_to() && cnf_handled_well()`:
the sum literal is the exclusive or of the three inputs, the carry literal
their majority (`fullAdder_enc`, `carry_enc`).
-/

import Flattening.Proof.Clauses
import Flattening.Impl.Adder

namespace Flattening

variable (P : PropIface)

theorem fullAdderClauses_iff (σ : Asg) (a b c co sum : Lit) :
    Clauses σ (fullAdderClauses a b c co sum) = true ↔
      (sum.eval σ = xor (xor (a.eval σ) (b.eval σ)) (c.eval σ) ∧
        co.eval σ = maj (a.eval σ) (b.eval σ) (c.eval σ)) := by
  simp only [fullAdderClauses, Clauses_cons, Clause_cons, Clause_nil, Clauses_nil,
    Lit.eval_not, maj]
  generalize a.eval σ = x
  generalize b.eval σ = y
  generalize c.eval σ = z
  generalize co.eval σ = u
  generalize sum.eval σ = w
  revert x y z u w
  decide

theorem carryClauses_iff (σ : Asg) (a b c x : Lit) :
    Clauses σ (carryClauses a b c x) = true ↔
      x.eval σ = maj (a.eval σ) (b.eval σ) (c.eval σ) := by
  simp only [carryClauses, Clauses_cons, Clause_cons, Clause_nil, Clauses_nil,
    Lit.eval_not, maj]
  generalize a.eval σ = p
  generalize b.eval σ = q
  generalize c.eval σ = r
  generalize x.eval σ = u
  revert p q r u
  decide

theorem Lit.isConst_eval_isTrue {l : Lit} (h : l.isConst = true) (σ : Asg) :
    l.eval σ = l.isTrue := by
  cases l with
  | const b => rfl
  | var v n => simp [Lit.isConst] at h

/-- What `constInput` finds: the constant's value and the other two
inputs, with the same majority and parity. -/
theorem constInput_spec {a b c x y : Lit} {v : Bool} (h : constInput a b c = some (v, x, y))
    {n : Nat} (ha : a.Below n) (hb : b.Below n) (hc : c.Below n) :
    x.Below n ∧ y.Below n ∧ ∀ σ,
      maj (a.eval σ) (b.eval σ) (c.eval σ) = maj v (x.eval σ) (y.eval σ) ∧
      xor (xor (a.eval σ) (b.eval σ)) (c.eval σ) = xor (xor v (x.eval σ)) (y.eval σ) := by
  unfold constInput at h
  by_cases h1 : a.isConst = true
  · simp only [h1, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨hb, hc, fun σ => ?_⟩
    rw [Lit.isConst_eval_isTrue h1]
    constructor <;> simp [maj]
  · by_cases h2 : b.isConst = true
    · simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨ha, hc, fun σ => ?_⟩
      rw [Lit.isConst_eval_isTrue h2]
      generalize b.isTrue = p; generalize a.eval σ = q; generalize c.eval σ = r
      revert p q r; decide
    · by_cases h3 : c.isConst = true
      · simp only [h1, h2, h3, Bool.false_eq_true, ite_true, ite_false, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨ha, hb, fun σ => ?_⟩
        rw [Lit.isConst_eval_isTrue h3]
        generalize c.isTrue = p; generalize a.eval σ = q; generalize b.eval σ = r
        revert p q r; decide
      · simp [h1, h2, h3] at h


theorem maj_self_left (x z : Bool) : maj x x z = x := by cases x <;> cases z <;> rfl
theorem maj_self_mid (x y : Bool) : maj x y x = x := by cases x <;> cases y <;> rfl
theorem maj_self_right (x y : Bool) : maj x y y = y := by cases x <;> cases y <;> rfl

theorem carry_enc {s : P.St} {a b c : Lit} (ha : a.Below (P.next s))
    (hb : b.Below (P.next s)) (hc : c.Below (P.next s)) :
    Encodes P s (carry P a b c s) (fun _ => True)
      (fun σ o => o.eval σ = maj (a.eval σ) (b.eval σ) (c.eval σ)) := by
  unfold carry
  by_cases hf : (P.hasSetTo && P.cnfWell) = true
  · simp only [hf, ite_true]
    by_cases hcnt : 2 ≤ a.isConst.toNat + b.isConst.toNat + c.isConst.toNat
    · simp only [hcnt, ite_true]
      refine Encodes.bind (P.land_enc ha hb) fun l1 b1 => ?_
      refine Encodes.bind (P.land_enc (ha.mono l1) (hc.mono l1)) fun l2 b2 => ?_
      refine Encodes.bind (P.lor_enc (HasBelow.mono l2 b1) b2) fun l3 b3 => ?_
      refine Encodes.bind (P.land_enc (hb.mono (by omega)) (hc.mono (by omega))) fun l4 b4 => ?_
      refine (P.lor_enc (HasBelow.mono l4 b3) b4).mono ?_
      intro σ _ e5 e4 e3 e2 e1
      rw [e5, e4, e3, e2, e1]; rfl
    · simp only [hcnt, ite_false]
      by_cases hab : a = b
      · subst hab; simp only [ite_true]
        exact Encodes.pure ha fun σ => (maj_self_left _ _).symm
      · simp only [hab, ite_false]
        by_cases hac : a = c
        · subst hac; simp only [ite_true]
          exact Encodes.pure ha fun σ => (maj_self_mid _ _).symm
        · simp only [hac, ite_false]
          by_cases hbc : b = c
          · subst hbc; simp only [ite_true]
            exact Encodes.pure hb fun σ => (maj_self_right _ _).symm
          · simp only [hbc, ite_false, PropIface.newVariable]
            have hn1 := P.newVar_next s
            apply fresh_clauses P (m := 1) hn1 (fun σ => P.newVar_sat s σ)
            · intro cl hcl
              have ha' := ha.mono (Nat.le_add_right (P.next s) 1)
              have hb' := hb.mono (Nat.le_add_right (P.next s) 1)
              have hc' := hc.mono (Nat.le_add_right (P.next s) 1)
              have hv0 : (Lit.var (P.next s) false).Below (P.next s + 1) := by
                show P.next s < P.next s + 1; omega
              simp only [carryClauses, List.mem_cons, List.mem_nil_iff, or_false] at hcl
              rcases hcl with h | h | h | h | h | h <;> subst h <;> simp [ha', hb', hc', hv0]
            · show P.next s < P.next s + 1; omega
            · intro σ h; exact (carryClauses_iff σ a b c _).mp h
            · intro σ
              have hag : Agree (P.next s) σ
                  (σ.set (P.next s) (maj (a.eval σ) (b.eval σ) (c.eval σ))) :=
                Asg.agree_set σ _ (Nat.le_refl _)
              refine ⟨_, hag, (carryClauses_iff _ a b c _).mpr ?_⟩
              rw [← Lit.eval_agree hag ha, ← Lit.eval_agree hag hb, ← Lit.eval_agree hag hc]
              simp only [Lit.eval_var_false, Asg.set_same]
  · simp only [hf, Bool.false_eq_true, ite_false]
    refine Encodes.bind (P.land_enc ha hb) fun l1 b1 => ?_
    refine Encodes.bind (P.land_enc (ha.mono l1) (hc.mono l1)) fun l2 b2 => ?_
    refine Encodes.bind (P.land_enc (hb.mono (by omega)) (hc.mono (by omega))) fun l3 b3 => ?_
    refine (P.lorL_enc (l := [_, _, _]) ?_).mono ?_
    · simp only [Bv.below_cons, Bv.below_nil, and_true]
      exact ⟨HasBelow.mono (Nat.le_trans l2 l3) b1, HasBelow.mono l3 b2, b3⟩
    · intro σ _ e4 e3 e2 e1
      simp only [List.any_cons, List.any_nil] at e4
      rw [e4, e3, e2, e1]; simp [maj, Bool.or_assoc]

theorem fullAdder_enc {s : P.St} {a b c : Lit} (ha : a.Below (P.next s))
    (hb : b.Below (P.next s)) (hc : c.Below (P.next s)) :
    Encodes P s (fullAdder P a b c s) (fun _ => True)
      (fun σ r => r.1.eval σ = xor (xor (a.eval σ) (b.eval σ)) (c.eval σ) ∧
        r.2.eval σ = maj (a.eval σ) (b.eval σ) (c.eval σ)) := by
  unfold fullAdder
  by_cases hf : (P.hasSetTo && P.cnfWell) = true
  · simp only [hf, ite_true]
    cases hci : constInput a b c with
    | some t =>
      obtain ⟨v, x, y⟩ := t
      obtain ⟨hx, hy, hsem⟩ := constInput_spec hci ha hb hc
      cases v with
      | true =>
        have h1 := P.lor_enc hx hy
        have h2 := P.lequal_enc (s := (P.lor x y s).2) (hx.mono h1.next_le) (hy.mono h1.next_le)
        refine h1.seq' h2 ⟨h2.below, HasBelow.mono h2.next_le h1.below⟩ ?_
        intro σ e1 e2
        obtain ⟨hm, hx3⟩ := hsem σ
        refine ⟨?_, ?_⟩
        · show _ = _; rw [e2, hx3]; cases x.eval σ <;> cases y.eval σ <;> rfl
        · show _ = _; rw [e1, hm]; cases x.eval σ <;> cases y.eval σ <;> rfl
      | false =>
        have h1 := P.land_enc hx hy
        have h2 := P.lxor_enc (s := (P.land x y s).2) (hx.mono h1.next_le) (hy.mono h1.next_le)
        refine h1.seq' h2 ⟨h2.below, HasBelow.mono h2.next_le h1.below⟩ ?_
        intro σ e1 e2
        obtain ⟨hm, hx3⟩ := hsem σ
        refine ⟨?_, ?_⟩
        · show _ = _; rw [e2, hx3]; cases x.eval σ <;> cases y.eval σ <;> rfl
        · show _ = _; rw [e1, hm]; cases x.eval σ <;> cases y.eval σ <;> rfl
    | none =>
      simp only [PropIface.newVariable]
      have hn1 := P.newVar_next s
      have hn2 := P.newVar_next (P.newVar s)
      rw [hn1]
      apply fresh_clauses P (m := 2)
      · rw [hn2, hn1]
      · intro σ; rw [P.newVar_sat, P.newVar_sat]
      · intro cl hcl
        simp only [fullAdderClauses, List.mem_cons, List.mem_nil_iff, or_false] at hcl
        have ha' := ha.mono (Nat.le_add_right (P.next s) 2)
        have hb' := hb.mono (Nat.le_add_right (P.next s) 2)
        have hc' := hc.mono (Nat.le_add_right (P.next s) 2)
        have hv0 : (Lit.var (P.next s) false).Below (P.next s + 2) := by
          show P.next s < P.next s + 2; omega
        have hv1 : (Lit.var (P.next s + 1) false).Below (P.next s + 2) := by
          show P.next s + 1 < P.next s + 2; omega
        rcases hcl with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
          simp [ha', hb', hc', hv0, hv1]
      · constructor
        · show P.next s + 1 < P.next s + 2; omega
        · show P.next s < P.next s + 2; omega
      · intro σ h
        exact (fullAdderClauses_iff σ a b c _ _).mp h
      · intro σ
        have hag : Agree (P.next s) σ
            ((σ.set (P.next s) (maj (a.eval σ) (b.eval σ) (c.eval σ))).set (P.next s + 1)
              (xor (xor (a.eval σ) (b.eval σ)) (c.eval σ))) :=
          (Asg.agree_set σ _ (Nat.le_refl _)).trans (Asg.agree_set _ _ (Nat.le_succ _))
        refine ⟨_, hag, (fullAdderClauses_iff _ a b c _ _).mpr ?_⟩
        rw [← Lit.eval_agree hag ha, ← Lit.eval_agree hag hb, ← Lit.eval_agree hag hc]
        refine ⟨?_, ?_⟩
        · simp only [Lit.eval_var_false, Asg.set_same]
        · simp only [Lit.eval_var_false]
          rw [Asg.set_other _ _ (by omega), Asg.set_same]
  · simp only [hf, Bool.false_eq_true, ite_false]
    refine Encodes.bind (carry_enc P ha hb hc) fun l1 b1 => ?_
    refine Encodes.bind (P.lxor_enc (ha.mono l1) (hb.mono l1)) fun l2 b2 => ?_
    refine Encodes.bind (P.lxor_enc b2 (hc.mono (by omega))) fun l3 b3 => ?_
    refine Encodes.pure ⟨b3, HasBelow.mono (Nat.le_trans l2 l3) b1⟩ ?_
    intro σ e3 e2 e1
    exact ⟨by rw [e3, e2], e1⟩
