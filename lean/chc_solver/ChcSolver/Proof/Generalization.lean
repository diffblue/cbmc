/-
Module: What the generalization heuristic may and may not do

`solveLoop` takes the generalization as a parameter, and the soundness
results in `Proof/Solver.lean` hold for any function satisfying `GenSound`:
it may add candidate invariants but must not drop one, and must not invent an
auxiliary fact.  This module discharges that obligation for the shipped
heuristic (`src/cprover/generalization.cpp`), which is the only thing anyone
has to check when the heuristic is changed.

It also records what the heuristic actually computes: the new invariant is a
*sub-disjunction* of the obligation that was given up on, so it implies it.
That is what "Does this actually strengthen the formula?"
(`generalization.cpp:137`) is asking, and dropping disjuncts is what makes the
candidate invariant stronger — the engine then has to prove more, in the hope
that what it has to prove no longer depends on the loop bound.
-/

import ChcSolver.Impl.Generalization
import ChcSolver.Proof.Solver

set_option autoImplicit false

namespace ChcSolver

attribute [local instance] Classical.propDecidable

variable {L : Lang} {S : Sys L}

/-- The heuristic either changes nothing, or adds one invariant to the frame
the obligation was dropped in — and that invariant implies the dropped
obligation. -/
theorem generalize_cases (fs : Frames L S) (d : Work L S) :
    generalize L fs d = fs ∨
      ∃ φ, generalize L fs d = addInvariant L fs d.frame φ ∧
        ∀ s, L.holds φ s → L.holds d.invariant s := by
  rw [generalize]
  by_cases hlt : (genChosen L fs d).length < (genKeys L d).length
  · refine Or.inr ⟨L.disjunction (genChosen L fs d), by simp only [hlt, ite_true],
      fun s hs => ?_⟩
    rw [L.holds_disjunction] at hs
    obtain ⟨ψ, hmem, hψ⟩ := hs
    rw [L.holds_disjuncts]
    refine ⟨ψ, ?_, hψ⟩
    rw [genChosen] at hmem
    exact mem_dedup (List.mem_filter.1 hmem).1
  · exact Or.inl (by simp only [hlt, ite_false])

/-- The shipped heuristic satisfies the only condition the soundness proofs
place on it. -/
theorem generalize_genSound : GenSound (generalize L (S := S)) := by
  intro fs d
  rcases generalize_cases fs d with heq | ⟨φ, heq, _⟩
  · rw [heq]
    exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  · rw [heq]
    refine ⟨fun f ψ h => ?_, fun f a h => ?_⟩
    · by_cases hf : f = d.frame
      · subst hf
        rw [addInvariant_invariants_self]
        exact List.mem_append.2 (Or.inl h)
      · rw [addInvariant_invariants_other fs hf φ]
        exact h
    · rw [addInvariant_auxiliaries] at h
      exact h

end ChcSolver
