/-
Module: Encodings that allocate variables and constrain them by clauses

`full_adder`, `carry` and `lt_or_le` allocate fresh variables and then add
clauses over them and the inputs.  `fresh_clauses` reduces the `Encodes`
claim for such an encoding to two statements about the clauses alone:
every assignment satisfying them satisfies the relation, and every
assignment of the inputs can be extended to one that satisfies them.
-/

import Flattening.Proof.Basic
import Flattening.Impl.Prim

namespace Flattening

/-- `σ` satisfies the clause `c`. -/
def Clause (σ : Asg) (c : List Lit) : Bool := c.any (Lit.eval σ)

/-- `σ` satisfies all the clauses `cs`. -/
def Clauses (σ : Asg) (cs : List (List Lit)) : Bool := cs.all (Clause σ)

@[simp] theorem Clauses_nil (σ : Asg) : Clauses σ [] = true := rfl
@[simp] theorem Clauses_cons (σ : Asg) (c : List Lit) (cs : List (List Lit)) :
    Clauses σ (c :: cs) = (Clause σ c && Clauses σ cs) := rfl
@[simp] theorem Clauses_append (σ : Asg) (cs ds : List (List Lit)) :
    Clauses σ (cs ++ ds) = (Clauses σ cs && Clauses σ ds) := by
  simp [Clauses, List.all_append]
@[simp] theorem Clause_nil (σ : Asg) : Clause σ [] = false := rfl
@[simp] theorem Clause_cons (σ : Asg) (l : Lit) (c : List Lit) :
    Clause σ (l :: c) = (l.eval σ || Clause σ c) := rfl

theorem Clause_iff (σ : Asg) (c : List Lit) :
    Clause σ c = true ↔ ∃ l ∈ c, l.eval σ = true := by
  simp [Clause, List.any_eq_true]

theorem Clause_agree {n : Nat} {σ σ' : Asg} {c : List Lit} (h : Agree n σ σ')
    (hc : HasBelow.below n c) : Clause σ c = Clause σ' c := by
  induction c with
  | nil => rfl
  | cons l c ihc =>
    rw [Bv.below_cons] at hc
    simp only [Clause_cons, Lit.eval_agree h hc.1, ihc hc.2]

theorem Clauses_agree {n : Nat} {σ σ' : Asg} {cs : List (List Lit)} (h : Agree n σ σ')
    (hcs : HasBelow.below n cs) : Clauses σ cs = Clauses σ' cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc : HasBelow.below n c := hcs c (List.mem_cons_self ..)
    have hcs' : HasBelow.below n cs := fun d hd => hcs d (List.mem_cons_of_mem _ hd)
    simp only [Clauses_cons, ih hcs', Clause_agree h hc]

variable (P : PropIface)

theorem lcnfs_next (cs : List (List Lit)) (s : P.St) : P.next (lcnfs P cs s) = P.next s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => simp [lcnfs, ih, P.lcnf_next]

theorem lcnfs_sat (cs : List (List Lit)) (s : P.St) (σ : Asg) :
    P.sat (lcnfs P cs s) σ ↔ P.sat s σ ∧ Clauses σ cs = true := by
  induction cs generalizing s with
  | nil => simp [lcnfs]
  | cons c cs ih =>
    simp only [lcnfs, ih, P.lcnf_sat, Clauses_cons, Bool.and_eq_true, ← Clause_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h0, h1, h2⟩
    · rintro ⟨h0, h1, h2⟩; exact ⟨⟨h0, h1⟩, h2⟩

/-- Fresh variables, constrained by clauses. -/
theorem fresh_clauses {α : Type} [HasBelow α] {s s₁ : P.St} {m : Nat}
    {cs : List (List Lit)} {out : α} {R : Asg → α → Prop}
    (hnext : P.next s₁ = P.next s + m)
    (hsat : ∀ σ, P.sat s₁ σ ↔ P.sat s σ)
    (hcs : HasBelow.below (P.next s + m) cs)
    (hout : HasBelow.below (P.next s + m) out)
    (hsound : ∀ σ, Clauses σ cs = true → R σ out)
    (hext : ∀ σ, ∃ σ', Agree (P.next s) σ σ' ∧ Clauses σ' cs = true) :
    Encodes P s (out, lcnfs P cs s₁) (fun _ => True) R where
  next_le := by simp [lcnfs_next, hnext]
  below := by simpa [lcnfs_next, hnext] using hout
  isLocal := by
    intro hl σ σ' ha
    simp only [lcnfs_next, hnext] at ha
    simp only [lcnfs_sat, hsat]
    rw [hl σ σ' (ha.mono (Nat.le_add_right _ _)), Clauses_agree ha hcs]
  sound := by
    intro σ hσ
    rw [lcnfs_sat, hsat] at hσ
    exact ⟨hσ.1, trivial, hsound σ hσ.2⟩
  ext := by
    intro hl σ hσ _
    obtain ⟨σ', ha, hc⟩ := hext σ
    refine ⟨σ', ha, ?_⟩
    rw [lcnfs_sat, hsat]
    exact ⟨(hl σ σ' ha).mp hσ, hc⟩

theorem lcnfs_enc {s : P.St} {cs : List (List Lit)} (hcs : HasBelow.below (P.next s) cs) :
    Encodes P s ((), lcnfs P cs s) (fun σ => Clauses σ cs = true) (fun _ _ => True) where
  next_le := by simp [lcnfs_next]
  below := trivial
  isLocal := by
    intro hl σ σ' ha
    rw [lcnfs_next] at ha
    simp only [lcnfs_sat]
    rw [hl σ σ' ha, Clauses_agree ha hcs]
  sound := fun σ hσ => let ⟨h0, h1⟩ := (lcnfs_sat P cs s σ).mp hσ; ⟨h0, h1, trivial⟩
  ext := fun _ σ hσ hq => ⟨σ, Agree.refl _ _, (lcnfs_sat P cs s σ).mpr ⟨hσ, hq⟩⟩

theorem newVariables_next (k : Nat) (s : P.St) :
    P.next (newVariables P k s).2 = P.next s + k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [newVariables, PropIface.newVariable, ih, P.newVar_next]; omega

theorem newVariables_sat (k : Nat) (s : P.St) (σ : Asg) :
    P.sat (newVariables P k s).2 σ ↔ P.sat s σ := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [newVariables, PropIface.newVariable, ih, P.newVar_sat]

/-- The variables `new_variables(k)` returns. -/
theorem newVariables_fst (k : Nat) (s : P.St) :
    (newVariables P k s).1 = (List.range k).map (fun i => Lit.var (P.next s + i) false) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [newVariables, PropIface.newVariable, ih, P.newVar_next, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    congr 1
    simp
    intro a _
    omega

theorem newVariables_length (k : Nat) (s : P.St) : (newVariables P k s).1.length = k := by
  simp [newVariables_fst]

theorem newVariables_below (k : Nat) (s : P.St) :
    HasBelow.below (P.next s + k) (newVariables P k s).1 := by
  rw [newVariables_fst]
  intro l hl
  simp only [List.mem_map, List.mem_range] at hl
  obtain ⟨i, hi, rfl⟩ := hl
  show P.next s + i < P.next s + k
  omega

end Flattening
