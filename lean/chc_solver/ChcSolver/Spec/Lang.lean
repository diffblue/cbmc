/-
Module: The formula fragment the solver uses, and the solver oracle

This module models no code.  It fixes the *interface* that the CHC engine has
to state formulas (`exprt`) and to its decision procedure, and says what the
operations mean.  Everything else in this development is stated in terms of
these.

The engine never looks inside a formula except to

  * compare it with `true` and with the formulas already in a frame
    (`src/cprover/inductiveness.cpp`, `is_subsumed`),
  * split a conjunction (`framet::add_invariant` and friends,
    `src/cprover/solver_types.cpp:22-62`),
  * substitute a state expression into it (`lambda_exprt::instantiate`,
    `src/cprover/propagate.cpp:74-75`),
  * build `cond ⇒ φ` (`src/cprover/propagate.cpp:104`),
  * split a disjunction and rebuild one (`src/cprover/generalization.cpp`),

so those are the operations `Lang` has, and no others.  Modelling `irept`
itself would buy nothing; see hw-cbmc's `doc/LEAN-FOR-EBMC.md` §5.
-/

set_option autoImplicit false

namespace ChcSolver

/-- The fragment of `exprt` the engine uses, together with its meaning.

`State` is a state `ς`, `Form` a state predicate, and `Upd` a *syntactic*
state expression such as `ς`, `ς[address := value]` or
`enter_scope(ς, address)`: the engine applies these by substitution, never by
evaluation, so the syntax and its denotation (`apply`) are separate fields. -/
structure Lang where
  State : Type
  Form : Type
  Upd : Type
  /-- `holds φ s` is `s(φ)`: the state predicate `φ` holds in state `s`. -/
  holds : Form → State → Prop
  /-- Denotation of a state expression. -/
  apply : Upd → State → State
  /-- `lambda_exprt({ς}, φ).instantiate({u})`, followed by
  `simplify_state_expr` and `simplify_expr` (`propagate.cpp:74-86`). -/
  inst : Upd → Form → Form
  /-- The specification of `inst`: substitution is sound *and* complete.  Both
  directions are used, by different verdicts — see `Proof/Solver.lean`. -/
  holds_inst : ∀ u φ s, holds (inst u φ) s ↔ holds φ (apply u s)
  /-- `true_exprt`. -/
  top : Form
  holds_top : ∀ s, holds top s
  /-- `false_exprt`. -/
  bot : Form
  holds_bot : ∀ s, ¬ holds bot s
  /-- The conjunct flattening of `framet::add_invariant`: `conjuncts φ` is the
  operand list when `φ.id() == ID_and`, and `[φ]` otherwise. -/
  conjuncts : Form → List Form
  holds_conjuncts : ∀ φ s, holds φ s ↔ ∀ ψ ∈ conjuncts φ, holds ψ s
  /-- `implies_exprt`. -/
  imp : Form → Form → Form
  holds_imp : ∀ φ ψ s, holds (imp φ ψ) s ↔ (holds φ s → holds ψ s)
  /-- The disjunct flattening of `frequency_mapt::setup_rec`. -/
  disjuncts : Form → List Form
  holds_disjuncts : ∀ φ s, holds φ s ↔ ∃ ψ ∈ disjuncts φ, holds ψ s
  /-- `disjunction(exprt::operandst)`. -/
  disjunction : List Form → Form
  holds_disjunction : ∀ l s, holds (disjunction l) s ↔ ∃ ψ ∈ l, holds ψ s

/-- The decision procedure, as a specification rather than as a `Bool`
function: every answer the engine *trusts* comes with the fact it is trusted
for.  hw-cbmc's `doc/LEAN-FOR-EBMC.md` §4 explains why an opaque `Bool`
oracle would make the soundness theorems vacuous.

Two queries occur in the engine, and the engine trusts three answers:

| query | code | trusted answer | field |
|---|---|---|---|
| `a ∧ ¬b` unsat? | `is_subsumed`, `inductiveness.cpp:58-90` | unsat | `query_sound` |
| `initial_state(ς) ∧ ¬φ` sat? | `counterexample_found.cpp:205-227` | sat | `base_sat` |
| | | unsat | `base_unsat` |

`query`'s *negative* answer carries no obligation: a spurious `false` only
costs effort.  The base-case query is trusted in **both** directions, which is
assumption A3 in `README.md` and the weak link in practice: an `unsat` that is
only unsat because the bit-vector encoding over-constrains a state expression
turns into a wrong `SUCCESS`, and a `sat` that is only sat because the
encoding leaves an unmodelled term unconstrained turns into a wrong
`REFUTED`. -/
structure Oracle (L : Lang) where
  /-- `is_subsumed`: `true` means "`b` follows from the conjunction `Γ`". -/
  query : List L.Form → L.Form → Bool
  query_sound : ∀ Γ φ, query Γ φ = true →
    ∀ s, (∀ γ ∈ Γ, L.holds γ s) → L.holds φ s
  /-- `counterexample_found`'s SAT call: `some s` is a state satisfying
  `initial_state(ς) ∧ ¬φ`, `none` is `unsat`. -/
  base : (L.State → Prop) → L.Form → Option L.State
  base_sat : ∀ init φ s, base init φ = some s → init s ∧ ¬ L.holds φ s
  base_unsat : ∀ init φ, base init φ = none → ∀ s, init s → L.holds φ s

end ChcSolver
