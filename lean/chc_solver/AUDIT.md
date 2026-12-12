# Audit: `src/cprover` ↔ `lean/chc_solver`

Every line number below is this file's own last commit: a change to an
audited function is expected to update its citations here in the same commit.
[`check-drift.sh`](check-drift.sh) reports audited functions that have changed
since, by taking the audited commit to be the one that last touched this file.
Non-empty output means the citations below need re-reading; it does not mean a
theorem is wrong. The line numbers were first taken at `4d72c6ad79`.

This is technique (A) of
[`LEAN-FOR-EBMC.md`](https://github.com/diffblue/hw-cbmc/blob/main/doc/LEAN-FOR-EBMC.md):
the algorithm is written in Lean and proved, and the C++ is audited against it
by eye. The mapping is the weak link; the table is what makes it checkable.

---

## 1. Findings

Four defects and three sharp edges that the modelling turned up, in order of
how much they matter. All but F6 are **fixed** here — F1 is a soundness bug
with a reproducer, F4 was machine-checked before being fixed; the arguments
are from the code.

### F1 — Nondeterministic choices were conflated across loop iterations (unsound `SUCCESS`) — fixed

A nondeterministic value becomes a free symbol named after the program
location it occurs at:

```cpp
// state_encoding.cpp:178-186
irep_idt identifier = "nondet::" + state_prefix +
                      std::to_string(loc->location_number) + "-" +
                      std::to_string(nondet_symbols.size());
```

The constraint that uses it quantifies over it
(`state_encoding.cpp:618-626`: `forall_exprt(binding, …)` where `binding` is
`{ς} ∪ nondet_symbols`), but `find_implications` keeps only the body:

```cpp
// solver_types.cpp:127-129
if(c.id() == ID_forall && to_forall_expr(c).where().id() == ID_implies)
{
  auto &implication = to_implies_expr(to_forall_expr(c).where());
```

and `propagate` instantiates only the state:

```cpp
// propagate.cpp:75-76
auto lambda_expr = lambda_exprt({state_expr()}, work.invariant);
auto instance = lambda_expr.instantiate({next_state});
```

So when a path traversed the same location twice — which the default
`--unwind 1` allows, since `count_frame(path, f) > loop_limit`
(`inductiveness.cpp:196`) permits two occurrences of a frame in a path — the
pre-image reused *one* symbol for *two* independent choices. The obligation
the solver proved was then the diagonal of the obligation it should prove,
which is weaker, so `SUCCESS` could be reported for a property that fails.
`workt::nondet_counter`, which existed for exactly the renaming that would
have fixed this, was never read or written anywhere in `src/`.

Reproducer, `regression/cprover/loops/nondet_in_loop1.c`:

```c
int a[2];
for(int i = 0; i < 2; i++)
  a[i] = nondet_int();
__CPROVER_assert(a[0] == a[1], "property 1");   // was: SUCCESS
```

`cprover --no-safety` reported `SUCCESS`. The unwound companion
`nondet_in_loop2.c`, where the two choices sit at two locations and so get two
symbols, reported `REFUTED`, and `cbmc --unwind 5` reports `FAILURE`.

**The fix.** `find_implications` keeps the symbols the constraint quantifies
over (`framet::implicationt::nondet_symbols`), and `propagate` renames them
apart for each use of the constraint, using the number of frames on the path
as the number that distinguishes uses (`framet::implicationt::renamed`).
`counterexample` recovers the same renaming from the path index, so traces
still resolve nondeterministic values. Numbering uses by path length rather
than from a global counter keeps obligations derived at the same depth
syntactically equal, which is what `is_subsumed`'s cheap membership tests
rely on. `nondet_in_loop1.c` is now `REFUTED` with `--unwind 2` and `DROPPED`
— not `SUCCESS` — at the default unwinding, and `workt::nondet_counter` is
gone.

In the Lean model, edges are deterministic state updates (`Lang.apply`).
Assumption A4 in [`README.md`](README.md) says what makes that a faithful
reading, and it is this renaming: a state can be taken to carry the choices
because each use of a constraint reads its own. The renaming is checked by
inspection and by the tests above, not by a theorem — a model that expressed
it would need a syntax of formulas with free symbols, and freshness would then
be the whole difficulty.

### F2 — A constraint shape nobody handles was silently dropped (unsound `SUCCESS` if reachable) — fixed

`propagate` acted on two left-hand sides and had no `else`:

```cpp
// propagate.cpp:89-108
if(implication.lhs.id() == ID_function_application) { … }           // Sxx(ς) ⇒ …
else if(implication.lhs.id() == ID_and &&
        to_and_expr(implication.lhs).op0().id() == ID_function_application)
{ … }                                                              // Sxx(ς) ∧ ς(c) ⇒ …
// (no else)
```

`counterexample_found` picks up `initial_state(ς)`
(`counterexample_found.cpp:203`) and ignores everything else. A constraint
with any other left-hand side therefore constrained nothing: the frame on its
right-hand side got states that no obligation was ever checked against. The
model makes this a constructor (`Edge.other`) with the weakest possible
semantics, so `Recognised` is a real hypothesis of the `SUCCESS` theorems —
and *not* of the refutation theorems, since an ignored constraint can only
hide a counterexample, never invent one.

**The fix.** `propagate` now has an `else` branch, which skips
`initial_state(ς)` left-hand sides explicitly — `counterexample_found` is what
looks at those — and fails an `INVARIANT` on anything else. The encoder emits
no such constraint, so this is unreachable by construction; the point is that
it can no longer be reached silently.

Two related edges in the same code:

* `to_and_expr(implication.lhs).op1()` (`propagate.cpp:104`) is the *second*
  operand. An `and` with three or more operands would lose every conjunct
  after it, making the computed pre-image `c₁ ⇒ φ` instead of
  `c₁ ∧ c₂ ⇒ φ` — stronger than the weakest precondition, so `SUCCESS` stays
  sound but `REFUTED`/`DROPPED` could be spurious. `forall_states_expr`
  (`state_encoding.cpp:427-437`) only builds binary `and`s, so this does not
  currently bite.
* `propagate` iterates the frame's incoming implications including the
  initial ones, and falls through for them. That is correct — the base case
  is `counterexample_found`'s job — but it is the same missing `else`.

### F3 — The base case ignored the right-hand side of initial constraints — fixed

```cpp
// counterexample_found.cpp:211-224
axioms.set_to_false(work.invariant);
axioms.set_to_true(implication.lhs);
axioms.emit();
```

The query was "`initial_state(ς) ∧ ¬work.invariant`", in the *same* `ς`. If an
initial constraint were `initial_state(ς) ⇒ Sxx(ς[update])`, the base case
would have been checked in the pre-update state, and `SUCCESS` would be
unsound. The encoder only emits `initial_state(ς) ⇒ SInitial(ς)`
(`state_encoding.cpp:936-942`), so it held; nothing in the solver checked it.

**The fix.** The obligation is instantiated at the right-hand side's state
expression first, exactly as `propagate` does, so the query is about the state
the constraint describes. For the encoder's output the instantiation is the
identity and no behaviour changes, which is why there is no test; what changes
is that the Lean development no longer needs its assumption `InitialPlain`,
and `reach_cand` and `baseFail_fails` lost a hypothesis.

### F4 — `overall_outcome` was order dependent — fixed

```cpp
// report_properties.cpp, before the fix
auto result = solver_resultt::ALL_PASS;
for(auto &property : properties)
  if(property.status == propertyt::ERROR)        result = ERROR;
  else if(property.status == propertyt::DROPPED) result = ERROR;
  else if(property.status == propertyt::REFUTED) result = SOME_FAIL;
return result;
```

That is a fold with no priority: the last non-passing property decided. One
refuted and one dropped property gave `ERROR` (exit code 6) or `SOME_FAIL`
(exit code 10) depending on which came first in the constraint file — i.e. on
source order. `Proof/Report.lean` used to prove that by `decide`:

```lean
theorem overallOutcome_order_dependent :
    overallOutcome [Status.refuted, Status.dropped] ≠
      overallOutcome [Status.dropped, Status.refuted] := by decide
```

`ALL_PASS` was also returned for an `UNKNOWN` property, which was sound only
because the solver happens to assign a status to every property — a separate
theorem (`solveAll_no_unknown`), and one `continue` away from being false.

**The fix.** Three flags and a priority: an error outranks a definite failure,
which outranks a property the engine gave up on (`DROPPED` or `UNKNOWN`),
which outranks a pass. That is the order `operator&=` on `property_statust`
uses (`src/goto-checker/properties.cpp:231-256`), so `cprover` and `cbmc` now
agree on what to report for a mixture of verdicts.
`overallOutcome_order_dependent` is replaced by `overallOutcome_perm` — the
outcome is a function of the multiset of verdicts — and
`overallOutcome_allPass_iff` is now an *iff*: `ALL_PASS` exactly when every
property passed. `regression/cprover/outcome/refuted_and_dropped1.c` is the
case that changes: it used to exit 6 and now exits 10, like the same two
properties in the other order.

### F5 — `frequencies.front()` on a possibly empty vector — fixed

```cpp
// generalization.cpp:135-143
for(auto entry : frequencies)
  if(entry->second == frequencies.front()->second)
    disjuncts.push_back(entry->first);
if(disjuncts.size() < frequencies.size())
```

`frequencies` is empty iff the frequency map has no keys, and
`frequency_mapt::setup_rec` (`generalization.cpp:71-80`) inserts a key for
every non-`or` node, so only a nullary `or` would get there — which
`disjunction()` never builds. It was an unguarded `begin()` dereference all
the same, and is now an explicit `if(frequencies.empty()) return false;`.

### F6 — A dropped obligation's path is one element short

```cpp
// inductiveness.cpp:202                        (dropped)
dropped.emplace_back(frame_ref, invariant, path);
// inductiveness.cpp:214-216                    (queued)
auto new_path = path;
new_path.push_back(frame_ref);
queue.emplace_back(f.ref, std::move(invariant), std::move(new_path));
```

A queued obligation records the frame it was derived for; a dropped one keeps
the caller's path. So a dropped item's `path` is one step shorter than the
chain it stands for. Harmless today — `generalization` uses only `frame` and
`invariant` (`generalization.cpp:96-116`) — but a trace printed from a dropped
item would be off by one. The Lean invariant `Chained` is therefore stated for
queue items only.

### F7 — Iterations were repeated after a generalization that changed nothing — fixed

When the frequency heuristic cannot strengthen, `generalization` returned
having changed nothing (`generalization.cpp:152-156`, "no, give up"). The
effort loop then called `inductiveness_check` again on frames whose invariants
and auxiliaries were unchanged and whose obligations are cleared at the start
of the check (`inductiveness.cpp:228-233`), so it recomputed the identical
`STEP_CASE_FAIL` — and again, until `iteration == 3`.

**The fix.** `generalization` returns whether it added a candidate invariant,
and the effort loop stops with `DROPPED` when it did not. `loops/forward1.c`
is the case in the regression suite that this changes: it used to run three
inductiveness checks and now runs two, with the same verdict. Nothing else in
the suite changes, and no timing claim comes with it — the saving is one check
out of three on properties that are given up on, and the suite's examples are
too small to measure.

On the Lean side, `solveLoop` takes the generalization as
`Frames → Work → Option Frames` and stops on `none`, which is why
`GenSound` now constrains it only when it returns `some`.

## 2. Mapping

### 2.1 `solver.cpp`

| C++ | lines | Lean | Notes |
|---|---|---|---|
| `solver(frames, …, properties, property_index)` | 50-117 | `solveLoop`, `solveProperty` (`Impl/Solver.lean`) | |
| `for(auto &frame : frames) frame.reset()` | 64-65 | `resetAll` | |
| `frames[property.frame.index].add_invariant(property.condition)` | 68 | `addInvariant … p.frame p.condition` | "We start with I = P" |
| `for(unsigned iteration = 0; true; iteration++)` | 70 | recursion on `fuel` | an unbounded loop with a counter compared against a constant *is* structural recursion on the remaining effort |
| `if(iteration == 3)` → `DROPPED` | 72-76 | `effortLimit`, the `fuel = 0` case | a parameter, so no theorem depends on the constant |
| `INDUCTIVE` → `PASS` | 87-89 | `Verdict.pass`, `Status.pass` | sound: `solveLoop_pass_sound` |
| `BASE_CASE_FAIL` → `REFUTED` iff `iteration == 0` | 91-97 | `if iteration = 0 then Verdict.refuted …` | sound: `solveLoop_refuted_sound`; that only iteration 0 can produce it: `solveLoop_refuted_iteration_zero` |
| `BASE_CASE_FAIL` → `DROPPED` otherwise | 98-103 | `Verdict.dropped` | claims nothing |
| `STEP_CASE_FAIL` → `generalization(…)` | 105-114 | `gen fs' w`, and `DROPPED` when it returns `none` | `gen` is a parameter; A6, F7 |
| `solver(constraints, …)` | 123-169 | `solveAll` + `Spec/System.lean` | `setup_frames`/`find_implications`/`find_properties` *produce* the model's input |
| `for(i = 0; i < properties.size(); i++)` | 153-157 | `solveAll`'s recursion on `todo` | the order matters: it decides which auxiliaries exist (A5) |
| `overall_outcome(properties)` | 168 | `overallOutcome` | F4 |
| `address_taken`, `solver_progress`, `report_properties`, `report_traces` | 128-165 | — | not modelled |

### 2.2 `inductiveness.cpp`

| C++ | lines | Lean | Notes |
|---|---|---|---|
| `is_subsumed` | 34-93 | `isSubsumed` (`Impl/Propagate.lean`) | sound: `isSubsumed_sound` |
| `if(b == true) return true` | 43-44 | `if b = L.top` | `operator==(const exprt &, bool)` (`std_expr.cpp:33-36`) means "is a boolean constant whose value is not `false`", so the test is on constant-ness and value, not irep identity; the model's syntactic equality with `L.top` is the same test up to that nuance |
| `if(a1.find(false_exprt()) != a1.end())` | 46-47 | `if L.bot ∈ a1` | `false` subsumes anything: discharged from `holds_bot` |
| `if(a1.find(b) != a1.end())` | 49-50 | `if b ∈ a1` | discharged from membership |
| axioms + `set_to_false(b)` + `solver()` | 58-90 | `O.query (a1 ++ a2 ++ a3) b` | trusted one way only (`query_sound`); the sets become lists — see `Impl/Frames.lean` |
| `count_frame` | 99-104 | `cnt` (`Util/Sum.lean`) | hand-rolled so no `BEq`/`LawfulBEq` plumbing is needed |
| `inductiveness_check` | 113-267 | `inductivenessCheck` (`Impl/Inductiveness.lean`) | |
| auxiliaries from `PASS`ed properties | 124-130 | `addAuxiliaries` | sound: `addAuxiliaries_sound`; A5 |
| the `propagator` lambda | 135-218 | `handle` | three branches: `handle_cases` |
| `if(invariant == true)` → trivial | 179-183 | `if φ = L.top then st` | |
| `is_subsumed(…)` → skip | 184-195 | `if isSubsumed … then st` | |
| `count_frame(path, frame_ref) > loop_limit` → drop | 196-203 | `if loopLimit < cnt g w.path` | this test is the termination argument: `budget_push` |
| `add_obligation` + `queue.emplace_back` | 205-217 | the third branch of `handle` | both happen together, which is what `Inv` relies on |
| seeding the queue from `invariants` | 221-226 | `seedQueue` | reversed: the model's list head is the C++ vector's back |
| clearing obligations | 228-233 | `clearObligations` | after seeding, so the seeded queue is unaffected |
| `while(!queue.empty())` | 235-263 | `run` / `oneStep` | terminates: `oneStep_more_measure` |
| `queue.back()` / `pop_back()` | 237-238 | the `w :: rest` case of `oneStep` | stack discipline |
| `counterexample_found` → `base_case_fail` | 248-255 | `StepResult.baseFail` | |
| `propagate(…)` | 257-258 | `propagateWork` | |
| `if(!dropped.empty())` → `step_case_fail` | 261-262 | `afterPropagate` | `dropped` is declared outside the loop (118) but returned from as soon as it is non-empty, so a fresh empty `dropped` per propagation behaves identically |
| `return inductiveness_resultt::inductive()` | 266 | `StepResult.done` | |

### 2.3 `propagate.cpp`

| C++ | lines | Lean | Notes |
|---|---|---|---|
| `propagate` | 33-123 | `propagateWork` / `propFold` | |
| `for(const auto &original_implication : f.implications)` | 53 | `propFold` over `S.edges w.frame` | |
| `original_implication.renamed(work.path.size())` | 63 | — | one use of a constraint, one copy of the choices it quantifies over: F1 |
| `implication.rhs.arguments().front()` | 74 | `Edge`'s `upd` field | the right-hand side is read uniformly, so the edge carries one update and the *left*-hand side decides the shape |
| `lambda_exprt({ς}, inv).instantiate({next_state})` | 75-76 | `L.inst upd φ` | specified by `holds_inst`, in both directions (A1) |
| double `simplify_state_expr` + `abort()` | 77-85 | — | not modelled: a non-idempotent rewrite becomes a crash, not a wrong verdict |
| `simplify_expr` | 87 | folded into `L.inst` / `L.imp` | |
| `ID_function_application` branch | 89-95 | `Edge.frame`, `edgeObligation` | |
| `ID_and` branch, `implies_exprt(cond1, …)` | 96-108 | `Edge.guarded`, `L.imp c (L.inst upd φ)` | `op1()` only — F2 |
| the `else` branch: `initial_state(ς)` skipped, anything else an `INVARIANT` | 109-122 | `Edge.other` + `Recognised` | F2 |

### 2.4 `counterexample_found.cpp`

| C++ | lines | Lean | Notes |
|---|---|---|---|
| `counterexample_found` | 192-241 | `counterexampleFound` / `firstViolation` | |
| `for(const auto &implication : f.implications)` with `ID_initial_state` | 201-203 | `initialOf`, `firstViolation` | first satisfiable initial edge wins; `unsat` moves on |
| instantiating the obligation at the right-hand side, then `set_to_false`/`set_to_true` | 211-224 | `O.base init (L.inst upd φ)` | trusted *both* ways (A3); F3 |
| `D_SATISFIABLE` → `counterexample(…)` | 228-231 | `StepResult.baseFail w s fs` | the model carries the oracle's state; `counterexample`'s trace construction (106-171) is not modelled, though it has to undo `propagate`'s renaming (138) |
| `D_ERROR` → `throw` | 234-235 | — | the model has no error verdict: an exception leaves no verdict to be unsound |
| `show_assignment` | 24-57 | — | all of it is `#if 0` |

### 2.5 `generalization.cpp`

| C++ | lines | Lean | Notes |
|---|---|---|---|
| `frequency_mapt::setup_rec` | 71-80 | `genKeys` = `dedup (L.disjuncts …)` | `std::map` keys are distinct, hence `dedup` |
| `frequency_mapt::count_rec` | 56-69 | `freq` | only existing keys are incremented, so keys ⊆ disjuncts of the dropped obligation |
| `frequencies()` + `std::sort` | 39-51 | `maxFreq` + `filter` | selecting all keys of maximal frequency is what the sort-then-prefix does, and is order independent; the *order* of disjuncts in the new invariant is not, and nothing depends on it |
| sources: `frame.invariants`, `frame.obligations` | 112-116 | `genSources` | |
| `disjunction(disjuncts)` + `add_invariant` | 145-146 | `addInvariant … (L.disjunction (genChosen …))` | `generalize_cases`: the new invariant implies the dropped obligation |
| `if(disjuncts.size() < frequencies.size())` | 143 | the `if` in `generalize` | F5 |
| `if(frequencies.empty()) return false;` | 122-123 | the `genKeys` test in `generalize` | F5 |
| `else { /* no, give up */ }` | 152-156 | `none` | F7 |

### 2.6 `solver_types.h` / `solver_types.cpp`

| C++ | lines | Lean | Notes |
|---|---|---|---|
| `framet` | h:40-126 | `Frame` (`Impl/Frames.lean`) | each vector + its companion `unordered_set` becomes one `List` |
| `framet::implications` | h:106 | `Sys.edges` | immutable during a run, so it lives in the system, not the frame |
| `framet::reset` | h:115-123 | `Frame.empty` / `resetAll` | |
| `add_auxiliary` / `add_invariant` / `add_obligation` | cpp:22-62 | `addAuxiliary` / `addInvariant` / `addObligation` | the `ID_and` flattening is `L.conjuncts`, specified by `holds_conjuncts` |
| `frame_reft`, `std::vector<framet>` | h:22-36 | `S.Frm`, `Frames L S = S.Frm → Frame L` | the engine only compares and dereferences frame references, never does arithmetic on them |
| `propertyt`, `statust` | h:138-182 | `Property`, `Status` | `trace` becomes `witness`: the work item and initial state the trace is built from |
| `workt` | h:188-204 | `Work` | |
| `framet::implicationt::nondet_symbols`, `renamed` | h:86-98, cpp:64-87 | — | the choices a constraint quantifies over, and one copy of them per use: F1 |
| `build_frame_map` / `find_frame` | cpp:89-97, 161-170 | — | the model indexes frames directly; `find_frame`'s `PRECONDITION(false)` is unreachable because `setup_frames` created a frame for every free state symbol |
| `setup_frames` | cpp:99-115 | `Sys.elems` | |
| `find_implications` | cpp:117-159 | `Sys.edges` | keeps the `∀` binder list, which is what makes the renaming possible: F1 |
| `find_properties` | cpp:172-202 | `Property.frame`, `Property.condition` | a property is `∀ς . Sxx(ς) ⇒ p(ς)` with a non-application right-hand side |

### 2.7 Deliberate differences

Places where the Lean is *not* a literal reading of the C++, written down
rather than normalised away:

| Difference | Why it is harmless |
|---|---|
| The queue is a list with its head where the C++ vector has its back; the seeded queue is reversed and `handle` prepends. | Exploration order is a heuristic. No theorem mentions it — which is itself worth knowing. |
| `dropped` is per propagation in the model, per check in the C++. | The C++ returns as soon as it is non-empty, so no propagation ever starts with a non-empty `dropped`. |
| `clearObligations` is applied before `seedQueue` in the model, after it in the C++. | Seeding reads `invariants` only. |
| Frame collections are lists, not vector + set pairs. | Only membership is used: by `is_subsumed` (through the oracle, whose soundness is stated for the conjunction) and by the queue seeding. Duplicates are visible to the model's oracle and not to the C++'s, which is why "a repeated check repeats its outcome" (F7) is an argument about the C++ rather than a theorem about the model. |
| The effort limit and `loop_limit` are parameters. | The theorems hold for every value, including the shipped `3` and the default `--unwind 1`. |
| The model is noncomputable (classical equality on formulas and frames). | Nothing here is executed; technique (B) of the methodology would need a computable model, and would need `Lang` to be a concrete syntax. |
