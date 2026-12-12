/-
Module: Axiom audit

A proof that silently relies on `sorryAx` is no proof, so the headline
results are listed here and their axiom dependencies printed.  Every line of
output must mention only `propext`, `Classical.choice` and `Quot.sound`.

This file is deliberately not part of the `ChcSolver` library; run it with

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean

`.github/workflows/lean-proof.yaml` does that and fails if any other axiom
appears.
-/

import ChcSolver

-- termination of the obligation queue
#print axioms ChcSolver.budget_push
#print axioms ChcSolver.propagateWork_qmeasure_lt
#print axioms ChcSolver.oneStep_more_measure
#print axioms ChcSolver.run_spec

-- `SUCCESS` is sound
#print axioms ChcSolver.isSubsumed_sound
#print axioms ChcSolver.handle_entails
#print axioms ChcSolver.propFold_entails
#print axioms ChcSolver.Inv_seed
#print axioms ChcSolver.Inv_oneStep
#print axioms ChcSolver.Inv_done
#print axioms ChcSolver.reach_cand
#print axioms ChcSolver.inductivenessCheck_saturated_sound
#print axioms ChcSolver.solveLoop_pass_sound

-- `REFUTED` is sound
#print axioms ChcSolver.reach_of_steps
#print axioms ChcSolver.Chained.seed
#print axioms ChcSolver.Chained.push
#print axioms ChcSolver.AllChained_oneStep
#print axioms ChcSolver.baseFail_counterexample
#print axioms ChcSolver.baseFail_fails
#print axioms ChcSolver.inductivenessCheck_baseCaseFail_fails
#print axioms ChcSolver.solveLoop_refuted_iteration_zero
#print axioms ChcSolver.solveLoop_refuted_sound

-- the whole solver
#print axioms ChcSolver.solveProperty_sound
#print axioms ChcSolver.solveProperty_status
#print axioms ChcSolver.solveAll_sound
#print axioms ChcSolver.solveAll_no_unknown

-- reporting
#print axioms ChcSolver.overallOutcome_eq
#print axioms ChcSolver.overallOutcome_perm
#print axioms ChcSolver.overallOutcome_allPass_iff
#print axioms ChcSolver.allPass_sound

-- the generalization heuristic
#print axioms ChcSolver.generalize_cases
#print axioms ChcSolver.generalize_genSound
