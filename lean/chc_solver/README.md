# Lean proof: soundness and termination of the CHC solver engine

A machine-checked model of the constrained-Horn-clause engine that `cprover`
uses — `src/cprover/solver.cpp`, `inductiveness.cpp`, `propagate.cpp`,
`counterexample_found.cpp`, `generalization.cpp` and the parts of
`solver_types.cpp` that build and update frames — with proofs that

* the obligation queue always runs dry, and the effort loop always ends, so
  every property gets a verdict;
* every `SUCCESS` means the property holds on all reachable states;
* every `REFUTED` means the property fails on a reachable state, reached by a
  run of `|path| - 1` steps from an initial state;
* neither of those depends on the generalization heuristic.

Audited against `src/cprover` as of the commit that last changed
[`AUDIT.md`](AUDIT.md) — `check-drift.sh` reports anything that has moved
since. Lean 4.36.0, **no external dependencies** (Lean core only, so it builds offline; Mathlib is deliberately
not used).

```bash
cd lean/chc_solver && lake build                              # a few seconds, warning-free
LEAN_PATH=.lake/build/lib/lean lean Axioms.lean               # axiom audit
./check-drift.sh                                              # has the audited C++ moved?
./check-citations.sh                                          # where does each line citation point?
```

For the methodology, and for how CBMC idioms map onto Lean, see
[`LEAN-FOR-EBMC.md`](https://github.com/diffblue/hw-cbmc/blob/main/doc/LEAN-FOR-EBMC.md)
in hw-cbmc. The code-to-model mapping, with pinned line citations, is in
[`AUDIT.md`](AUDIT.md) — **including four defects the modelling found**, one
of them a soundness bug with a reproducer now in
`regression/cprover/loops/nondet_in_loop1.c`.

---

## What this proof does and does not claim

**It is a proof about the algorithm, not about the C++.** There is no formal
semantics of C++ here. Each module quotes the C++ it models in its header, so
the step from code to model is checkable by eye — but it is an audit, not a
mechanised refinement. If the C++ changes, the model does not follow
automatically; `check-drift.sh` says when that has happened.

**Proved:** termination of the obligation queue (`oneStep_more_measure`) and
of the effort loop (structural recursion on the effort bound); soundness of
`SUCCESS` (`solveAll_sound`, first conjunct) and of `REFUTED`
(`solveAll_sound`, second conjunct, and `baseFail_counterexample` for the
trace length); that no property is left undecided
(`solveAll_no_unknown`); and what `ALL_PASS` means (`allPass_sound`).

**Not modelled at all** (and therefore not covered by any theorem here):

| Not modelled | Consequence |
|---|---|
| `state_encoding.cpp`, `c_safety_checks.cpp`, `instrument_contracts.cpp` | The model *starts* from the constraint system. Whether the constraints faithfully describe the C program — including which safety properties are generated — is a separate question, and the larger risk. |
| `axioms.cpp`, `bv_pointers_wide.cpp`, `boolbv`, MiniSat | The decision procedure is the `Oracle` interface in `Spec/Lang.lean`: three trusted answers, no implementation. |
| `simplify_state_expr.cpp`, `simplify_expr` | Folded into `Lang.inst`, which is *specified* to preserve meaning in both directions. The double-simplification check and the `abort()` on disagreement (`propagate.cpp:78-84`) are not modelled: that check converts a non-idempotent rewrite into a crash, not into a wrong verdict, so leaving it out loses no verdict. |
| `counterexample()`'s trace construction (`counterexample_found.cpp:106-181`), `report_traces.cpp` | The proof shows a counterexample *exists* and says how long it is; it does not show that the printed trace is that counterexample, and nothing in the engine checks it either. |
| `equality_propagation.cpp`, `address_taken.cpp`, `may_alias.cpp`, `solver_progress.cpp`, printing | Control flow and heuristics around the proved core. |
| `find_properties`/`find_implications`/`setup_frames` | These *produce* the model's input; the shapes they recognise are what `Edge` enumerates. |

## Assumptions

Each is either a property of the surrounding code that the proof relies on, or
a restriction on when the theorems apply. A1-A5 are the ones that can bite.

* **A1 — The formula operations mean what `Lang` says.** In particular
  `Lang.holds_inst`: instantiating a state expression into a formula and
  simplifying the result preserves meaning *in both directions*. `SUCCESS`
  uses one direction, `REFUTED` the other. This is where
  `simplify_state_expr.cpp` is trusted.
* **A2 — `Recognised S`: every constraint has a left-hand side the engine
  acts on.** `propagate` handles `Sxx(ς)` and `Sxx(ς) ∧ ς(c)` and has **no
  else branch** (`propagate.cpp:88-107`), and `counterexample_found` handles
  `initial_state(ς)` (`counterexample_found.cpp:203`). A constraint of any
  other shape is silently ignored, and then `SUCCESS` is unsound — which is
  why `Spec/System.lean` models it as `Edge.other`, gives it the weakest
  possible semantics, and makes `Recognised` a hypothesis of the `SUCCESS`
  theorems. The refutation theorems do not need it.
* **A3 — The base-case query is trusted in both directions.**
  `Oracle.base_sat` and `Oracle.base_unsat`. An `unsat` that only holds
  because the bit-vector encoding over-constrains an unmodelled state
  expression is a wrong `SUCCESS`; a `sat` that only holds because the
  encoding leaves an unmodelled term unconstrained is a wrong `REFUTED`. The
  latter is a known, observed class of false alarms; the engine does not
  replay its counterexamples, so nothing catches it at run time.
  By contrast `is_subsumed`'s query is trusted in one direction only
  (`Oracle.query_sound`): a spurious `false` only costs effort.
* **A4 — `InitialPlain S`: initial constraints do not update the state.**
  `counterexample_found` asks the solver about `work.invariant` and
  `initial_state(ς)` in the same `ς`, ignoring the right-hand side's state
  expression (`counterexample_found.cpp:213-215`). True of what
  `state_encoding.cpp:936-942` emits; nothing in the solver enforces it.
* **A5 — Nondeterminism is one choice per use of a constraint.** The model's
  edges are deterministic state updates (`Lang.apply`). A constraint that
  encodes a nondeterministic instruction quantifies over the choice that
  instruction makes, as a symbol named after the program location
  (`state_encoding.cpp:178-186`), and `propagate` renames those bound symbols
  apart for every use of the constraint (`framet::implicationt::renamed`).
  That is what licenses the model's reading: a state can be taken to carry the
  choices, with each use of a constraint reading its own. The renaming is
  checked by inspection and by
  `regression/cprover/loops/nondet_in_loop1.c`, not by a theorem — without it
  two uses share one symbol, the engine proves only the diagonal obligation,
  and `SUCCESS` is unsound. See finding F1 in [`AUDIT.md`](AUDIT.md).
* **A6 — Auxiliary facts come from properties that hold.** The engine assumes
  earlier `PASS`ed properties while proving a later one
  (`inductiveness.cpp:124-130`); `solveAll_sound` discharges this by
  induction over the property list, in the order the engine uses.
* **A7 — The generalization heuristic is `GenSound`.** When it returns frames
  at all, it may add candidate invariants but must not drop one, and must not
  invent an auxiliary fact; when it returns nothing the effort loop gives up.
  `Proof/Generalization.lean` proves the shipped heuristic satisfies this.
  Nothing else about it is assumed — in particular no theorem depends on the
  frequency counting, the `std::sort`, or the disjunct selection.
* **A8 — The frames are finitely many and the frame vector is the one
  `Sys.elems` enumerates.** Used only by the termination measure.

## Layout

```
ChcSolver/Spec/     what the input is and what a verdict must mean; models no code
ChcSolver/Impl/     the model of the C++, each module headed by the code it models
ChcSolver/Proof/    the theorems
ChcSolver/Util/     list sums and counting, in place of Mathlib's Finset
Axioms.lean         axiom audit: no `sorryAx` anywhere
check-drift.sh      per-function freshness check against the audited commit
check-citations.sh  prints every line citation with the line it points at
AUDIT.md            the code-to-model mapping, and the findings
```

The split is the one `LEAN-FOR-EBMC.md` §4 recommends: a reviewer can check
that `Spec/` says what one wants, and that `Impl/` is a faithful reading of
the C++, without reading a single proof. The only proof obligations that could
not leave `Impl/` are the ones Lean requires with a definition — the
termination measure of `run`.

## The three theorems to read first

```lean
-- Proof/Solver.lean
theorem solveAll_sound (hRec : Recognised S) (hInit : InitialPlain S)
    (O : Oracle L) (ll el : Nat) (gen : Frames L S → Work L S → Frames L S)
    (hgen : GenSound gen) :
    ∀ (todo done : List (Property L S)) (fs : Frames L S), … →
      ∀ p ∈ solveAll L O ll el gen done todo fs,
        (p.status = Status.pass → Holds S p.frame p.condition) ∧
          (p.status = Status.refuted → Fails S p.frame p.condition)

-- Proof/Chain.lean: the counterexample, with its length
theorem baseFail_counterexample … :
    (∃ init upd, Edge.initial init upd ∈ S.edges w.frame ∧ init s) ∧
      ∃ t, Steps S (w.path.length - 1) w.frame s Fp t ∧ ¬ L.holds P t

-- Impl/Inductiveness.lean: termination of the obligation queue
theorem oneStep_more_measure (O : Oracle L) (loopLimit : Nat)
    {st st' : LoopState L S} (h : oneStep L O loopLimit st = StepResult.more st') :
    qmeasure S loopLimit st'.queue < qmeasure S loopLimit st.queue
```

`Holds S f p` is `∀ s, Reach S f s → L.holds p s` and `Fails` is its negation
with a witness; `Reach` is the least model of the constraint system
(`Spec/System.lean`).
