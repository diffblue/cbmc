/-
Module: What the reported outcome means

`overall_outcome` (`src/cprover/report_properties.cpp:103-115`) folds the
per-property statuses into the process-level `solver_resultt`.  Two things are
worth proving about it, and one of them is a defect.

* `overallOutcome_allPass` — `ALL_PASS` is returned only if no property is
  `ERROR`, `DROPPED` or `REFUTED`.  Together with `solveAll_no_unknown` that
  gives `allPass_sound`: `ALL_PASS` really does mean every property holds.
* `overallOutcome_order_dependent` — the fold has no priority order, so the
  *last* non-passing property decides.  A run with one refuted and one dropped
  property reports `SOME_FAIL` or `ERROR` depending on which comes first in
  the constraint file.  This is machine-checked by `decide`, not argued.
-/

import ChcSolver.Proof.Solver

set_option autoImplicit false

namespace ChcSolver

attribute [local instance] Classical.propDecidable

/-- `ALL_PASS` is only reached through statuses that claim nothing bad. -/
theorem overallOutcome_allPass :
    ∀ (l : List Status), overallOutcome l = SolverResult.allPass →
      ∀ st ∈ l, st = Status.pass ∨ st = Status.unknown := by
  have key : ∀ (l : List Status) (r : SolverResult),
      l.foldl (fun r st =>
        match st with
        | Status.error => SolverResult.error
        | Status.dropped => SolverResult.error
        | Status.refuted => SolverResult.someFail
        | Status.pass => r
        | Status.unknown => r) r = SolverResult.allPass →
      r = SolverResult.allPass ∧
        ∀ st ∈ l, st = Status.pass ∨ st = Status.unknown := by
    intro l
    induction l with
    | nil =>
      intro r h
      exact ⟨h, fun st hst => absurd hst List.not_mem_nil⟩
    | cons a rest ih =>
      intro r h
      rw [List.foldl_cons] at h
      obtain ⟨hstep, hrest⟩ := ih _ h
      cases a with
      | error => simp at hstep
      | dropped => simp at hstep
      | refuted => simp at hstep
      | pass =>
        refine ⟨hstep, fun st hst => ?_⟩
        rcases List.mem_cons.1 hst with heq | hr
        · exact Or.inl heq
        · exact hrest st hr
      | unknown =>
        refine ⟨hstep, fun st hst => ?_⟩
        rcases List.mem_cons.1 hst with heq | hr
        · exact Or.inr heq
        · exact hrest st hr
  intro l h
  exact (key l SolverResult.allPass h).2

/-- Order dependence: the same multiset of verdicts gives two different
process outcomes.  `SOME_FAIL` becomes exit code 10 and `ERROR` exit code 6,
so this is visible to a caller. -/
theorem overallOutcome_order_dependent :
    overallOutcome [Status.refuted, Status.dropped] ≠
      overallOutcome [Status.dropped, Status.refuted] := by decide

/-- …and the fold really does let a later `REFUTED` mask an earlier
`DROPPED`. -/
example : overallOutcome [Status.dropped, Status.refuted] =
    SolverResult.someFail := by decide

example : overallOutcome [Status.refuted, Status.dropped] =
    SolverResult.error := by decide

/-- `ALL_PASS` means every property holds.

This needs `solveAll_no_unknown`: `overall_outcome` ignores `UNKNOWN`, so
without the fact that the solver assigns a status to every property, an
undecided property would be reported as a pass. -/
theorem allPass_sound {L : Lang} {S : Sys L} (hRec : Recognised S)
    (hInit : InitialPlain S) (O : Oracle L) (ll el : Nat)
    (gen : Frames L S → Work L S → Frames L S) (hgen : GenSound gen)
    (props : List (Property L S)) (fs : Frames L S)
    (h : overallOutcome
      ((solveAll L O ll el gen [] props fs).map Property.status) =
      SolverResult.allPass) :
    ∀ p ∈ solveAll L O ll el gen [] props fs,
      Holds S p.frame p.condition := by
  intro p hp
  have hstatus : p.status = Status.pass ∨ p.status = Status.unknown :=
    overallOutcome_allPass _ h p.status (List.mem_map.2 ⟨p, hp, rfl⟩)
  have hnot : p.status ≠ Status.unknown :=
    solveAll_no_unknown O ll el gen props [] fs
      (fun q hq => absurd hq List.not_mem_nil) p hp
  rcases hstatus with hpass | hunk
  · exact (solveAll_sound hRec hInit O ll el gen hgen props [] fs
      (fun q hq => absurd hq List.not_mem_nil)
      (fun q hq => absurd hq List.not_mem_nil) p hp).1 hpass
  · exact absurd hunk hnot

end ChcSolver
