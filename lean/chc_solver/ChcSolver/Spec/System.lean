/-
Module: The constrained Horn clause system, and what reachability means

This module models no code either: it says what the input of the engine *is*
and what a verdict about it would have to mean.  The engine's own reading of
that input — which shapes it recognises — is `Impl/`'s business.

The input is a vector of constraints (`solver(const std::vector<exprt> &...)`,
`src/cprover/solver.cpp:117`).  `setup_frames` turns every free state
predicate symbol into a frame, and `find_implications`
(`src/cprover/solver_types.cpp:117-159`) files every constraint of the shape

    ∀ ς . lhs ⇒ Syy(rhs-state)

under the frame `Syy` named on the right.  So a frame carries its *incoming*
edges, and that is what `Edge` below is.
-/

import ChcSolver.Spec.Lang

set_option autoImplicit false

namespace ChcSolver

/-- An incoming edge of a frame: one constraint with this frame on the right
of `⇒`.  The four constructors are exactly the four left-hand sides the
engine distinguishes; `rhs` is always `f(apply upd ς)`, because `propagate`
reads the right-hand side uniformly as
`implication.rhs.arguments().front()` (`propagate.cpp:73`).

* `initial init upd` — `initial_state(ς) ⇒ f(ς[upd])`, recognised by
  `counterexample_found` (`counterexample_found.cpp:203`) and *not* by
  `propagate`.
* `frame g upd` — `Sg(ς) ⇒ f(ς[upd])`, `propagate.cpp:88-94`.
* `guarded g c upd` — `Sg(ς) ∧ ς(c) ⇒ f(ς[upd])`, `propagate.cpp:95-107`.
* `other` — any other left-hand side.  The engine has **no else branch**
  (`propagate.cpp:107`) and `counterexample_found` skips it too, so such a
  constraint is silently dropped.  It is a constructor here rather than an
  omission so that the theorems have to say what they assume about it; see
  `Recognised` and assumption A2 in `README.md`. -/
inductive Edge (L : Lang) (Frm : Type) where
  | initial (init : L.State → Prop) (upd : L.Upd)
  | frame (src : Frm) (upd : L.Upd)
  | guarded (src : Frm) (cond : L.Form) (upd : L.Upd)
  | other

/-- The frame graph: the `std::vector<framet>` of `setup_frames`, with each
frame's `implications` list.  `elems`/`complete` are the vector itself: the
frames are a finite, enumerable collection, which is what the termination
measure in `Impl/Inductiveness.lean` counts over. -/
structure Sys (L : Lang) where
  Frm : Type
  elems : List Frm
  complete : ∀ f, f ∈ elems
  edges : Frm → List (Edge L Frm)

variable {L : Lang} (S : Sys L)

/-- Every incoming edge of every frame has a left-hand side the engine
recognises.  A system failing this has constraints that no part of the engine
looks at. -/
def Recognised : Prop :=
  ∀ f : S.Frm, ∀ e ∈ S.edges f, e ≠ Edge.other

/-- Initial edges do not update the state.

`counterexample_found` asks the solver about `work.invariant` and
`initial_state(ς)` *in the same* `ς` (`counterexample_found.cpp:213-214`): it
ignores the right-hand side's state expression.  If an initial constraint
were `initial_state(ς) ⇒ Sxx(ς[update])`, the base case would be checked in
the wrong state.  The encoder only ever emits `initial_state(ς) ⇒ SInitial(ς)`
(`state_encoding.cpp:938-942`), so this holds for its output; it is a
hypothesis here because nothing in the solver enforces it. -/
def InitialPlain : Prop :=
  ∀ (f : S.Frm) init upd, Edge.initial init upd ∈ S.edges f →
    ∀ s, L.apply upd s = s

/-- `Reach f s`: the CHC system can derive `f(s)`.

This is the least model of the constraints, i.e. the standard semantics of a
CHC system, with one deliberate crudeness: an `other` edge makes *every*
state of its frame derivable.  We do not know what such a constraint says —
the engine does not look — so the only safe reading is the weakest one.  That
makes `Recognised` a genuine hypothesis of `Proof/Closure.lean` rather than
decoration, and it leaves the refutation theorem free of it, because
`Steps` below never uses this rule. -/
inductive Reach {L : Lang} (S : Sys L) : S.Frm → L.State → Prop where
  | initial {f init upd s} (he : Edge.initial init upd ∈ S.edges f)
      (hs : init s) : Reach S f (L.apply upd s)
  | frame {f g upd s} (he : Edge.frame g upd ∈ S.edges f)
      (hg : Reach S g s) : Reach S f (L.apply upd s)
  | guarded {f g c upd s} (he : Edge.guarded g c upd ∈ S.edges f)
      (hg : Reach S g s) (hc : L.holds c s) : Reach S f (L.apply upd s)
  | other {f s} (he : Edge.other ∈ S.edges f) : Reach S f s

/-- `Steps n g s h t`: following `n` recognised non-initial edges forward from
state `s` in frame `g` leads to state `t` in frame `h`.

This is the forward reading of a `workt::path`, which the engine builds
backwards (`inductiveness.cpp:214-216`) and `counterexample`
(`counterexample_found.cpp:124`) walks in reverse to print a trace. -/
inductive Steps {L : Lang} (S : Sys L) :
    Nat → S.Frm → L.State → S.Frm → L.State → Prop where
  | refl {f s} : Steps S 0 f s f s
  | frame {n f g h upd s t} (he : Edge.frame g upd ∈ S.edges f)
      (hr : Steps S n f (L.apply upd s) h t) : Steps S (n + 1) g s h t
  | guarded {n f g c h upd s t} (he : Edge.guarded g c upd ∈ S.edges f)
      (hc : L.holds c s) (hr : Steps S n f (L.apply upd s) h t) :
      Steps S (n + 1) g s h t

/-- A segment of recognised edges keeps reachability: this is what turns the
engine's `path` into an actual counterexample. -/
theorem reach_of_steps {n : Nat} {g h : S.Frm} {s t : L.State}
    (hs : Steps S n g s h t) : Reach S g s → Reach S h t := by
  induction hs with
  | refl => exact fun h => h
  | frame he _ ih => exact fun hr => ih (Reach.frame he hr)
  | guarded he hc _ ih => exact fun hr => ih (Reach.guarded he hr hc)

/-- What it means for the engine's answer to be right.  A property is a pair
of a frame and a state predicate, read as `∀ς . Sxx(ς) ⇒ p(ς)`
(`find_properties`, `src/cprover/solver_types.cpp:172-202`). -/
def Holds (f : S.Frm) (p : L.Form) : Prop :=
  ∀ s, Reach S f s → L.holds p s

/-- …and what it means for it to be wrong. -/
def Fails (f : S.Frm) (p : L.Form) : Prop :=
  ∃ s, Reach S f s ∧ ¬ L.holds p s

end ChcSolver
