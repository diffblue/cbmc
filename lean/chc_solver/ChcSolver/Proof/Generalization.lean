/-
Module: What the generalization heuristic may and may not do

`solveLoop` takes the generalization as a parameter, and the soundness
results in `Proof/Solver.lean` hold for any function satisfying `GenSound`:
it may add candidate invariants but must not drop one, and must not invent an
auxiliary fact.  This module discharges that obligation for the shipped
heuristic (`src/cprover/generalization.cpp`), which is the only thing anyone
has to check when the heuristic is changed.

It also records what the heuristic actually computes: when it returns frames
at all, the new invariant is a *sub-disjunction* of the obligation that was
given up on, so it implies it.
That is what "Does this actually strengthen the formula?"
(`generalization.cpp:142`) is asking, and dropping disjuncts is what makes the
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
theorem generalize_cases (fs : Frames L S) (d : Work L S) {fs' : Frames L S}
    (h : generalize L fs d = some fs') :
    ∃ φ, fs' = addInvariant L fs d.frame φ ∧
      ∀ s, L.holds φ s → L.holds d.invariant s := by
  rw [generalize] at h
  by_cases h0 : (genKeys L d).isEmpty = true
  · simp [h0] at h
  by_cases hlt : (genChosen L fs d).length < (genKeys L d).length
  · simp only [h0, hlt, Bool.false_eq_true, ite_false, ite_true,
      Option.some.injEq] at h
    refine ⟨L.disjunction (genChosen L fs d), h.symm, fun s hs => ?_⟩
    rw [L.holds_disjunction] at hs
    obtain ⟨ψ, hmem, hψ⟩ := hs
    rw [L.holds_disjuncts]
    refine ⟨ψ, ?_, hψ⟩
    rw [genChosen] at hmem
    exact mem_dedup (List.mem_filter.1 hmem).1
  · simp [h0, hlt] at h

/-- The shipped heuristic satisfies the only condition the soundness proofs
place on it. -/
theorem generalize_genSound : GenSound (generalize L (S := S)) := by
  intro fs d fs' h
  obtain ⟨φ, heq, _⟩ := generalize_cases fs d h
  rw [heq]
  refine ⟨fun f ψ hψ => ?_, fun f a ha => ?_⟩
  · by_cases hf : f = d.frame
    · subst hf
      rw [addInvariant_invariants_self]
      exact List.mem_append.2 (Or.inl hψ)
    · rw [addInvariant_invariants_other fs hf φ]
      exact hψ
  · rw [addInvariant_auxiliaries] at ha
    exact ha

end ChcSolver
