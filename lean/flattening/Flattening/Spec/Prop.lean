/-
Module: The propositional back end `bv_utilst` builds on (`propt`)

`bv_utilst` (`src/solvers/flattening/bv_utils.h`) holds a reference to a
`propt` (`src/solvers/prop/prop.h`) and builds every circuit through its
virtual methods.  Which `propt` that is varies: `cnft` and its SAT-solver
subclasses in CBMC, the AIG builders in hw-cbmc, and others.  So the model does
not implement `propt`; it says what any `propt` has to do, and the theorems
hold for every implementation that does it.  That is assumption A1 of the
README.

A `propt` is a state (`St`) that has allocated `next` variables and
accumulated a set of constraints, denoted by `sat s σ`: the assignment `σ`
satisfies the constraints of `s`.

* A *gate* (`land`, `lor`, `lxor`, `lequal`, `limplies`, `lselect`, and the
  vector versions of `land` and `lor`) returns a literal that equals the
  Boolean function of its inputs in every model of the new constraints
  (`GateLaw.sound`), and adds constraints that every model of the old ones
  can be extended to satisfy (`GateLaw.ext`).  It may return an input, a
  constant, or a fresh variable: `cnft::land` returns `b` when `a` is true,
  `a` when `a == b`, and so on.  Nothing is assumed about *which* literal is
  returned, so the theorems hold whatever constant propagation the back end
  does.
* `new_variable()` returns a fresh, unconstrained variable; the model fixes
  its number to `next`, which is a renaming.
* `lcnf(clause)` adds the clause; `l_set_to(l, b)` and `set_equal(a, b)`
  constrain a literal.  They add exactly that constraint.

`has_set_to()` and `cnf_handled_well()` are the two flags `bv_utils.cpp`
branches on.  Every `propt` in CBMC returns `true` for both (`prop.h`); in
hw-cbmc, `aig_prop_baset` returns `false` for both and
`aig_prop_constraintt` `true` only for `has_set_to()`.  The model keeps them
as parameters so that every encoding is covered.

The laws are hypotheses on the inputs: a gate is only specified for inputs
that mention allocated variables (`Below`).  `Proof/Consistency.lean` gives
a concrete `PropIface` (a Tseitin CNF builder), so the laws are satisfiable
and the theorems are not vacuous.
-/

import Flattening.Spec.Literal

namespace Flattening

/-- The constraints of a state mention only allocated variables. -/
def LocalWith {St : Type} (next : St → Nat) (sat : St → Asg → Prop)
    (s : St) : Prop :=
  ∀ σ σ', Agree (next s) σ σ' → (sat s σ ↔ sat s σ')

/-- What a gate has to do: `r` is the result of applying it in state `s`,
and `f` the Boolean function it is to compute. -/
structure GateLaw {St : Type} (next : St → Nat) (sat : St → Asg → Prop)
    (s : St) (r : Lit × St) (f : Asg → Bool) : Prop where
  next_le : next s ≤ next r.2
  below : r.1.Below (next r.2)
  isLocal : LocalWith next sat s → LocalWith next sat r.2
  sound : ∀ σ, sat r.2 σ → sat s σ ∧ r.1.eval σ = f σ
  ext : LocalWith next sat s → ∀ σ, sat s σ →
    ∃ σ', Agree (next s) σ σ' ∧ sat r.2 σ'

/-- `propt`, as far as `bv_utilst` uses it. -/
structure PropIface where
  St : Type
  next : St → Nat
  sat : St → Asg → Prop
  /-- `propt::has_set_to()` -/
  hasSetTo : Bool
  /-- `propt::cnf_handled_well()` -/
  cnfWell : Bool
  land : Lit → Lit → St → Lit × St
  lor : Lit → Lit → St → Lit × St
  lxor : Lit → Lit → St → Lit × St
  lequal : Lit → Lit → St → Lit × St
  limplies : Lit → Lit → St → Lit × St
  /-- `lselect(a, b, c)` is `a ? b : c`. -/
  lselect : Lit → Lit → Lit → St → Lit × St
  /-- `land(const bvt &)` -/
  landL : List Lit → St → Lit × St
  /-- `lor(const bvt &)` -/
  lorL : List Lit → St → Lit × St
  newVar : St → St
  lcnf : List Lit → St → St
  /-- `l_set_to(a, value)` -/
  lsetTo : Lit → Bool → St → St
  setEqual : Lit → Lit → St → St
  land_law : ∀ s a b, a.Below (next s) → b.Below (next s) →
    GateLaw next sat s (land a b s) (fun σ => a.eval σ && b.eval σ)
  lor_law : ∀ s a b, a.Below (next s) → b.Below (next s) →
    GateLaw next sat s (lor a b s) (fun σ => a.eval σ || b.eval σ)
  lxor_law : ∀ s a b, a.Below (next s) → b.Below (next s) →
    GateLaw next sat s (lxor a b s) (fun σ => xor (a.eval σ) (b.eval σ))
  lequal_law : ∀ s a b, a.Below (next s) → b.Below (next s) →
    GateLaw next sat s (lequal a b s) (fun σ => a.eval σ == b.eval σ)
  limplies_law : ∀ s a b, a.Below (next s) → b.Below (next s) →
    GateLaw next sat s (limplies a b s) (fun σ => !a.eval σ || b.eval σ)
  lselect_law : ∀ s a b c, a.Below (next s) → b.Below (next s) →
    c.Below (next s) →
    GateLaw next sat s (lselect a b c s)
      (fun σ => if a.eval σ then b.eval σ else c.eval σ)
  landL_law : ∀ s (l : List Lit), (∀ a ∈ l, a.Below (next s)) →
    GateLaw next sat s (landL l s) (fun σ => l.all (Lit.eval σ))
  lorL_law : ∀ s (l : List Lit), (∀ a ∈ l, a.Below (next s)) →
    GateLaw next sat s (lorL l s) (fun σ => l.any (Lit.eval σ))
  /-- `new_variable()` returns variable `next s`, unconstrained. -/
  newVar_next : ∀ s, next (newVar s) = next s + 1
  newVar_sat : ∀ s σ, sat (newVar s) σ ↔ sat s σ
  lcnf_next : ∀ c s, next (lcnf c s) = next s
  lcnf_sat : ∀ c s σ, sat (lcnf c s) σ ↔ sat s σ ∧ ∃ l ∈ c, l.eval σ = true
  lsetTo_next : ∀ l b s, next (lsetTo l b s) = next s
  lsetTo_sat : ∀ l b s σ, sat (lsetTo l b s) σ ↔ sat s σ ∧ l.eval σ = b
  setEqual_next : ∀ a b s, next (setEqual a b s) = next s
  setEqual_sat : ∀ a b s σ,
    sat (setEqual a b s) σ ↔ sat s σ ∧ a.eval σ = b.eval σ

namespace PropIface

variable (P : PropIface)

/-- The constraints of `s` mention only allocated variables. -/
abbrev Local (s : P.St) : Prop := LocalWith P.next P.sat s

/-- `new_variable()`, with the literal it returns. -/
def newVariable (s : P.St) : Lit × P.St := (Lit.var (P.next s) false, P.newVar s)

end PropIface

end Flattening
