/-
Module: What the reported outcome means

`overall_outcome` (`src/cprover/report_properties.cpp`) turns the
per-property statuses into the process-level `solver_resultt`.  Two things are
worth proving about it.

* `overallOutcome_allPass_iff` — `ALL_PASS` is returned exactly when every
  property passed.  With `solveAll_sound` that gives `allPass_sound`:
  `ALL_PASS` means every property holds.
* `overallOutcome_perm` — the outcome depends on the multiset of statuses and
  not on their order.  It used to: the function was a fold in which the last
  non-passing property decided, so one refuted and one dropped property gave
  exit code 6 or 10 depending on which came first in the constraint file (see
  finding F4 in `AUDIT.md`, and
  `regression/cprover/outcome/refuted_and_dropped1.c`).
-/

import ChcSolver.Proof.Solver

set_option autoImplicit false

namespace ChcSolver

attribute [local instance] Classical.propDecidable

/-- The three scans, as membership. -/
theorem any_mem (l : List Status) (st : Status) :
    (l.any fun s => s = st) = true ↔ st ∈ l := by
  rw [List.any_eq_true]
  refine ⟨fun ⟨x, hx, hpx⟩ => ?_, fun h => ⟨st, h, by simp⟩⟩
  simp only [decide_eq_true_eq] at hpx
  exact hpx ▸ hx

theorem any_mem_or (l : List Status) (st₁ st₂ : Status) :
    (l.any fun s => s = st₁ || s = st₂) = true ↔ st₁ ∈ l ∨ st₂ ∈ l := by
  rw [List.any_eq_true]
  refine ⟨fun ⟨x, hx, hpx⟩ => ?_, fun h => ?_⟩
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hpx
    rcases hpx with h | h
    · exact Or.inl (h ▸ hx)
    · exact Or.inr (h ▸ hx)
  · rcases h with h | h
    · exact ⟨st₁, h, by simp⟩
    · exact ⟨st₂, h, by simp⟩

/-- What `overall_outcome` computes, as a priority rather than as a scan. -/
theorem overallOutcome_eq (l : List Status) :
    overallOutcome l =
      if Status.error ∈ l then SolverResult.error
      else if Status.refuted ∈ l then SolverResult.someFail
      else if Status.dropped ∈ l ∨ Status.unknown ∈ l then SolverResult.error
      else SolverResult.allPass := by
  rw [overallOutcome]
  simp only [any_mem, any_mem_or]

/-- The outcome is a function of the multiset of verdicts: it used to depend
on their order. -/
theorem overallOutcome_perm {l l' : List Status} (h : l.Perm l') :
    overallOutcome l = overallOutcome l' := by
  rw [overallOutcome_eq, overallOutcome_eq]
  simp only [h.mem_iff]

/-- `ALL_PASS` is returned exactly when every property passed. -/
theorem overallOutcome_allPass_iff (l : List Status) :
    overallOutcome l = SolverResult.allPass ↔ ∀ st ∈ l, st = Status.pass := by
  rw [overallOutcome_eq]
  by_cases h1 : Status.error ∈ l
  · simp only [h1]
    exact ⟨fun h => absurd h (by simp), fun h => absurd (h _ h1) (by simp)⟩
  by_cases h2 : Status.refuted ∈ l
  · simp only [h1, h2]
    exact ⟨fun h => absurd h (by simp), fun h => absurd (h _ h2) (by simp)⟩
  by_cases h3 : Status.dropped ∈ l ∨ Status.unknown ∈ l
  · simp only [h1, h2, h3]
    refine ⟨fun h => absurd h (by simp), fun h => ?_⟩
    rcases h3 with h3 | h3
    · exact absurd (h _ h3) (by simp)
    · exact absurd (h _ h3) (by simp)
  · simp only [h1, h2, h3]
    refine ⟨fun _ st hst => ?_, fun _ => rfl⟩
    have hd : Status.dropped ∉ l := fun h => h3 (Or.inl h)
    have hu : Status.unknown ∉ l := fun h => h3 (Or.inr h)
    cases st with
    | pass => rfl
    | error => exact absurd hst h1
    | refuted => exact absurd hst h2
    | dropped => exact absurd hst hd
    | unknown => exact absurd hst hu

/-- `ALL_PASS` means every property holds.

The engine leaves no property `UNKNOWN` (`solveAll_no_unknown`), but this no
longer has to be known for the outcome to be meaningful: an undecided property
is reported as `ERROR`, not as a pass. -/
theorem allPass_sound {L : Lang} {S : Sys L} (hRec : Recognised S)
    (hInit : InitialPlain S) (O : Oracle L) (ll el : Nat)
    (gen : Frames L S → Work L S → Option (Frames L S)) (hgen : GenSound gen)
    (props : List (Property L S)) (fs : Frames L S)
    (h : overallOutcome
      ((solveAll L O ll el gen [] props fs).map Property.status) =
      SolverResult.allPass) :
    ∀ p ∈ solveAll L O ll el gen [] props fs,
      Holds S p.frame p.condition := by
  intro p hp
  have hstatus : p.status = Status.pass :=
    (overallOutcome_allPass_iff _).1 h p.status (List.mem_map.2 ⟨p, hp, rfl⟩)
  exact (solveAll_sound hRec hInit O ll el gen hgen props [] fs
    (fun q hq => absurd hq List.not_mem_nil)
    (fun q hq => absurd hq List.not_mem_nil) p hp).1 hstatus

end ChcSolver
