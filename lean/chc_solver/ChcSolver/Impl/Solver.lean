/-
Module: The per-property loop, the property loop, and the reported outcome

Models `src/cprover/solver.cpp` and `overall_outcome`
(`src/cprover/report_properties.cpp:103-139`).

    void solver(frames, address_taken, solver_options, ns, properties,
                property_index)
    {
      auto &property = properties[property_index];
      // Clean up
      for(auto &frame : frames) frame.reset();
      // We start with I = P.
      frames[property.frame.index].add_invariant(property.condition);

      for(unsigned iteration = 0; true; iteration++)
      {
        if(iteration == 3) // limit the effort
        {
          property.status = propertyt::DROPPED;
          return; // give up
        }
        auto result = inductiveness_check(frames, address_taken,
          solver_options, ns, properties, property_index);
        switch(result.outcome)
        {
        case inductiveness_resultt::INDUCTIVE:
          property.status = propertyt::PASS;
          return; // done
        case inductiveness_resultt::BASE_CASE_FAIL:
          if(iteration == 0)
          {
            // no generalization done, so this is a counterexample
            property.status = propertyt::REFUTED;
            return; // DONE
          }
          else
          {
            // Invariant was generalized too much. Try something weaker.
            property.status = propertyt::DROPPED;
            return;
          }
        case inductiveness_resultt::STEP_CASE_FAIL:
          // Invariant is too weak or too strong to be inductive.
          if(!generalization(frames, *result.work, property, solver_options))
          {
            property.status = propertyt::DROPPED;
            return;
          }
          break;
        }
      }
    }

    solver_resultt solver(constraints, solver_options, ns)
    {
      const auto address_taken = ::address_taken(constraints);
      auto frames = setup_frames(constraints);
      find_implications(constraints, frames);
      auto properties = find_properties(constraints, frames);
      if(properties.empty()) { ...; return solver_resultt::ALL_PASS; }
      // solve each property separately, in order of occurence
      for(std::size_t i = 0; i < properties.size(); i++)
        solver(frames, address_taken, solver_options, ns, properties, i);
      report_properties(properties);
      ...
      return overall_outcome(properties);
    }

    solver_resultt overall_outcome(const std::vector<propertyt> &properties)
    {
      bool some_error = false, some_fail = false, some_unknown = false;
      for(auto &property : properties)
        switch(property.status)
        {
        case propertyt::ERROR:   some_error = true;   break;
        case propertyt::REFUTED: some_fail = true;    break;
        case propertyt::DROPPED:
        case propertyt::UNKNOWN: some_unknown = true; break;
        case propertyt::PASS:    break;
        }
      if(some_error)        return solver_resultt::ERROR;
      else if(some_fail)    return solver_resultt::SOME_FAIL;
      else if(some_unknown) return solver_resultt::ERROR;
      else                  return solver_resultt::ALL_PASS;
    }

Modelling notes.

* `iteration == 3` is the shipped effort limit, hard coded.  It is a
  parameter here (`effortLimit`), so that the theorems do not quietly depend
  on the constant, and `solveLoop` recurses on it: an unbounded `for(;;)` with
  a counter compared against a constant *is* structural recursion on the
  remaining effort, and writing it that way is what makes the termination of
  the outer loop a fact rather than an assumption.
* `generalization` is a parameter `gen`, not a call: see
  `Impl/Generalization.lean`.  Its `bool` result is `Option` here: `none` is
  "nothing weaker to try", and the effort loop then stops instead of
  repeating a check whose outcome cannot change.
* The `frames` vector is threaded through the property loop exactly as the
  C++ does, even though `resetAll` at the start of each property makes the
  threading unobservable.  Keeping it visible is the point: were `reset` ever
  dropped, the model would leak state in the same way the C++ would.
* `address_taken`, `solver_progress`, `report_properties`' printing and
  `report_traces` are out of scope; `setup_frames`, `find_implications` and
  `find_properties` are the *input* of this model (`Spec/System.lean`).
-/

import ChcSolver.Impl.Generalization

set_option autoImplicit false

namespace ChcSolver

attribute [local instance] Classical.propDecidable

variable {L : Lang} {S : Sys L}

/-- The verdict of the per-property loop, with the data the C++ records in
`propertyt::status` and `propertyt::trace`. -/
inductive Verdict (L : Lang) (S : Sys L) where
  | pass
  | refuted (w : Work L S) (s : L.State)
  | dropped

/-- The `for(unsigned iteration = 0; true; iteration++)` loop.  `fuel` is
`effortLimit - iteration`. -/
noncomputable def solveLoop (L : Lang) (O : Oracle L) {S : Sys L}
    (loopLimit : Nat) (gen : Frames L S → Work L S → Option (Frames L S))
    (props : List (Property L S)) (fuel iteration : Nat) (fs : Frames L S) :
    Verdict L S × Frames L S :=
  match fuel with
  | 0 => (Verdict.dropped, fs)
  | fuel + 1 =>
    match inductivenessCheck L O loopLimit props fs with
    | (InductivenessResult.saturated, fs') => (Verdict.pass, fs')
    | (InductivenessResult.baseCaseFail w s, fs') =>
      if iteration = 0 then (Verdict.refuted w s, fs') else (Verdict.dropped, fs')
    | (InductivenessResult.stepCaseFail w, fs') =>
      match gen fs' w with
      | none => (Verdict.dropped, fs')
      | some fs'' =>
        solveLoop L O loopLimit gen props fuel (iteration + 1) fs''

/-- `solver(frames, …, properties, property_index)` for one property. -/
noncomputable def solveProperty (L : Lang) (O : Oracle L) {S : Sys L}
    (loopLimit effortLimit : Nat)
    (gen : Frames L S → Work L S → Option (Frames L S))
    (props : List (Property L S)) (p : Property L S) (fs : Frames L S) :
    Property L S × Frames L S :=
  let fs0 := addInvariant L (resetAll fs) p.frame p.condition
  match solveLoop L O loopLimit gen props effortLimit 0 fs0 with
  | (Verdict.pass, fs') => ({ p with status := Status.pass }, fs')
  | (Verdict.refuted w s, fs') =>
    ({ p with status := Status.refuted, witness := some (w, s) }, fs')
  | (Verdict.dropped, fs') => ({ p with status := Status.dropped }, fs')

/-- The property loop: each property in order, with the verdicts of the
earlier ones available as auxiliaries. -/
noncomputable def solveAll (L : Lang) (O : Oracle L) {S : Sys L}
    (loopLimit effortLimit : Nat)
    (gen : Frames L S → Work L S → Option (Frames L S))
    (done todo : List (Property L S)) (fs : Frames L S) :
    List (Property L S) :=
  match todo with
  | [] => done
  | p :: rest =>
    match solveProperty L O loopLimit effortLimit gen done p fs with
    | (p', fs') =>
      solveAll L O loopLimit effortLimit gen (done ++ [p']) rest fs'

/-- `solver_resultt` — `solver.h:20-25`. -/
inductive SolverResult where
  | allPass
  | someFail
  | error
  deriving DecidableEq, Repr

/-- `overall_outcome`: an error outranks a definite failure, which outranks a
property the engine gave up on, which outranks a pass.  The three scans are
the three flags of the C++, and the priority is the one `operator&=` on
`property_statust` uses, so that `cprover` and `cbmc` agree on a mixture of
verdicts.  Unlike the fold this replaces, it does not depend on the order of
the properties: `overallOutcome_perm`. -/
def overallOutcome (l : List Status) : SolverResult :=
  if l.any (fun st => st = Status.error) then
    SolverResult.error
  else if l.any (fun st => st = Status.refuted) then
    SolverResult.someFail
  else if l.any (fun st => st = Status.dropped || st = Status.unknown) then
    SolverResult.error
  else
    SolverResult.allPass

end ChcSolver
