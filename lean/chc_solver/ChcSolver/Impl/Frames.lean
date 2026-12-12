/-
Module: Frames and work items

Models `src/cprover/solver_types.h` and `src/cprover/solver_types.cpp`.

    class framet
    {
      symbol_exprt symbol;
      std::vector<exprt> invariants;
      std::unordered_set<exprt, irep_hash> invariants_set;
      std::vector<exprt> obligations;
      std::unordered_set<exprt, irep_hash> obligations_set;
      std::vector<exprt> auxiliaries;
      std::unordered_set<exprt, irep_hash> auxiliaries_set;
      std::vector<implicationt> implications;
      ...
      void reset()
      {
        invariants.clear(); invariants_set.clear();
        obligations.clear(); obligations_set.clear();
        auxiliaries.clear(); auxiliaries_set.clear();
      }
    };

    void framet::add_invariant(exprt invariant)
    {
      if(invariant.id() == ID_and)
      {
        for(const auto &conjunct : to_and_expr(invariant).operands())
          add_invariant(conjunct);
      }
      else
      {
        invariants_set.insert(invariant);
        invariants.push_back(std::move(invariant));
      }
    }

(`add_obligation` and `add_auxiliary` are the same code on the other two
fields.)

Modelling notes.

* Each `std::vector` plus its companion `std::unordered_set` is one `List`
  here.  The vector is what `generalization` and the queue seeding iterate;
  the set is what `is_subsumed` conjoins.  The two never disagree about
  membership, so a `List` with duplicates models both — the only visible
  difference is that `is_subsumed` is given a duplicate-free conjunction,
  which cannot change the answer of a sound oracle.
* `implications` is not here: a frame's incoming edges never change during a
  run, so they live in `Sys.edges` (`Spec/System.lean`).
* `framet::symbol`, `source_location` and the printing are out of scope.
* `std::vector<framet>` indexed by `frame_reft` becomes a function
  `S.Frm → Frame L`; `frame_reft`'s `std::size_t` arithmetic has no
  counterpart because the engine only ever compares and dereferences frame
  references, never adds to them.
-/

import ChcSolver.Spec.System

set_option autoImplicit false

namespace ChcSolver

attribute [local instance] Classical.propDecidable

/-- `framet`, minus the fields that do not change during a run. -/
structure Frame (L : Lang) where
  invariants : List L.Form
  obligations : List L.Form
  auxiliaries : List L.Form

/-- The `std::vector<framet>` of `solver()`. -/
abbrev Frames (L : Lang) (S : Sys L) := S.Frm → Frame L

namespace Frame

/-- `framet::reset`. -/
def empty (L : Lang) : Frame L := ⟨[], [], []⟩

end Frame

variable {L : Lang} {S : Sys L}

/-- `for(auto &frame : frames) frame.reset();` — `solver.cpp:64-65`. -/
def resetAll (_fs : Frames L S) : Frames L S := fun _ => Frame.empty L

/-- Replace one frame. -/
noncomputable def setFrame (fs : Frames L S) (f : S.Frm) (fr : Frame L) :
    Frames L S :=
  fun g => if g = f then fr else fs g

@[simp] theorem setFrame_same (fs : Frames L S) (f : S.Frm) (fr : Frame L) :
    setFrame fs f fr f = fr := by simp [setFrame]

theorem setFrame_other {fs : Frames L S} {f g : S.Frm} {fr : Frame L}
    (h : g ≠ f) : setFrame fs f fr g = fs g := by simp [setFrame, h]

/-- `framet::add_invariant`, including the conjunct flattening. -/
noncomputable def addInvariant (L : Lang) {S : Sys L} (fs : Frames L S)
    (f : S.Frm) (φ : L.Form) : Frames L S :=
  setFrame fs f { fs f with invariants := (fs f).invariants ++ L.conjuncts φ }

/-- `framet::add_obligation`. -/
noncomputable def addObligation (L : Lang) {S : Sys L} (fs : Frames L S)
    (f : S.Frm) (φ : L.Form) : Frames L S :=
  setFrame fs f { fs f with obligations := (fs f).obligations ++ L.conjuncts φ }

/-- `framet::add_auxiliary`. -/
noncomputable def addAuxiliary (L : Lang) {S : Sys L} (fs : Frames L S)
    (f : S.Frm) (φ : L.Form) : Frames L S :=
  setFrame fs f { fs f with auxiliaries := (fs f).auxiliaries ++ L.conjuncts φ }

/-- `frame.obligations.clear(); frame.obligations_set.clear();` for every
frame — `inductiveness.cpp:228-233`. -/
def clearObligations (fs : Frames L S) : Frames L S :=
  fun g => { fs g with obligations := [] }

/-- The formulas a frame *claims*: the candidate invariant.  Every one of
these is also an obligation the engine must discharge, which is the content
of `Proof/Closure.lean`. -/
def cand (fs : Frames L S) (f : S.Frm) : List L.Form :=
  (fs f).invariants ++ (fs f).obligations

/-- The conjunction `is_subsumed` is given: `a1`, `a2`, `a3` of
`inductiveness.cpp:184-191`.  The auxiliaries are *assumed*, not proved, in
this run. -/
def ctx (fs : Frames L S) (f : S.Frm) : List L.Form :=
  (fs f).invariants ++ (fs f).obligations ++ (fs f).auxiliaries

theorem mem_cand_iff (fs : Frames L S) (f : S.Frm) (φ : L.Form) :
    φ ∈ cand fs f ↔ φ ∈ (fs f).invariants ∨ φ ∈ (fs f).obligations := by
  simp [cand, List.mem_append]

theorem mem_ctx_iff (fs : Frames L S) (f : S.Frm) (φ : L.Form) :
    φ ∈ ctx fs f ↔
      φ ∈ (fs f).invariants ∨ φ ∈ (fs f).obligations ∨ φ ∈ (fs f).auxiliaries := by
  simp [ctx, List.mem_append]

theorem mem_ctx_of_mem_cand {fs : Frames L S} {f : S.Frm} {φ : L.Form}
    (h : φ ∈ cand fs f) : φ ∈ ctx fs f := by
  rw [mem_cand_iff] at h
  rw [mem_ctx_iff]
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem mem_ctx_of_mem_aux {fs : Frames L S} {f : S.Frm} {φ : L.Form}
    (h : φ ∈ (fs f).auxiliaries) : φ ∈ ctx fs f := by
  rw [mem_ctx_iff]
  exact Or.inr (Or.inr h)

/-- Monotonicity of a frame's context: every assumption `is_subsumed` was
given before is still available.  `EntailedBy` in `Proof/Closure.lean` is
monotone along this. -/
def Grows (fs fs' : Frames L S) : Prop :=
  ∀ (f : S.Frm) (φ : L.Form), φ ∈ ctx fs f → φ ∈ ctx fs' f

theorem Grows.refl (fs : Frames L S) : Grows fs fs := fun _ _ h => h

theorem Grows.trans {fs₁ fs₂ fs₃ : Frames L S} (h₁ : Grows fs₁ fs₂)
    (h₂ : Grows fs₂ fs₃) : Grows fs₁ fs₃ := fun f φ h => h₂ f φ (h₁ f φ h)

/-- What the queue loop does to the frames, exactly: it calls
`add_obligation` and nothing else.  Invariants and auxiliaries are therefore
*unchanged*, which is what lets a property's candidate invariant and the
auxiliary facts survive a run. -/
def ObligOnly (fs fs' : Frames L S) : Prop :=
  ∀ f : S.Frm, (fs' f).invariants = (fs f).invariants ∧
    (fs' f).auxiliaries = (fs f).auxiliaries ∧
    ∀ φ, φ ∈ (fs f).obligations → φ ∈ (fs' f).obligations

theorem ObligOnly.refl (fs : Frames L S) : ObligOnly fs fs :=
  fun _ => ⟨rfl, rfl, fun _ h => h⟩

theorem ObligOnly.trans {fs₁ fs₂ fs₃ : Frames L S} (h₁ : ObligOnly fs₁ fs₂)
    (h₂ : ObligOnly fs₂ fs₃) : ObligOnly fs₁ fs₃ := by
  intro f
  obtain ⟨hi₁, ha₁, ho₁⟩ := h₁ f
  obtain ⟨hi₂, ha₂, ho₂⟩ := h₂ f
  exact ⟨by rw [hi₂, hi₁], by rw [ha₂, ha₁], fun φ h => ho₂ φ (ho₁ φ h)⟩

theorem ObligOnly.grows {fs fs' : Frames L S} (h : ObligOnly fs fs') :
    Grows fs fs' := by
  intro f φ hφ
  obtain ⟨hi, ha, ho⟩ := h f
  rw [mem_ctx_iff] at hφ
  rw [mem_ctx_iff, hi, ha]
  rcases hφ with hφ | hφ | hφ
  · exact Or.inl hφ
  · exact Or.inr (Or.inl (ho φ hφ))
  · exact Or.inr (Or.inr hφ)

theorem ObligOnly.cand {fs fs' : Frames L S} (h : ObligOnly fs fs')
    {f : S.Frm} {φ : L.Form} (hφ : φ ∈ cand fs f) : φ ∈ cand fs' f := by
  obtain ⟨hi, _, ho⟩ := h f
  rw [mem_cand_iff] at hφ
  rw [mem_cand_iff, hi]
  rcases hφ with hφ | hφ
  · exact Or.inl hφ
  · exact Or.inr (ho φ hφ)

theorem obligOnly_addObligation (fs : Frames L S) (f : S.Frm) (φ : L.Form) :
    ObligOnly fs (addObligation L fs f φ) := by
  intro g
  by_cases hg : g = f
  · subst hg
    refine ⟨?_, ?_, ?_⟩
    · rw [addObligation, setFrame_same]
    · rw [addObligation, setFrame_same]
    · intro ψ h
      rw [addObligation, setFrame_same]
      exact List.mem_append.2 (Or.inl h)
  · rw [addObligation, setFrame_other hg]
    exact ⟨rfl, rfl, fun _ h => h⟩

theorem grows_addObligation (fs : Frames L S) (f : S.Frm) (φ : L.Form) :
    Grows fs (addObligation L fs f φ) :=
  (obligOnly_addObligation fs f φ).grows

theorem mem_cand_addObligation_self (fs : Frames L S) (f : S.Frm)
    {φ ψ : L.Form} (h : ψ ∈ L.conjuncts φ) :
    ψ ∈ cand (addObligation L fs f φ) f := by
  rw [addObligation, mem_cand_iff, setFrame_same]
  exact Or.inr (List.mem_append.2 (Or.inr h))

theorem mem_cand_addObligation {fs : Frames L S} {f g : S.Frm} {φ ψ : L.Form}
    (h : ψ ∈ cand fs g) : ψ ∈ cand (addObligation L fs f φ) g := by
  by_cases hg : g = f
  · subst hg
    rw [mem_cand_iff] at h
    rw [addObligation, mem_cand_iff, setFrame_same]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_append.2 (Or.inl h))
  · rw [addObligation, mem_cand_iff, setFrame_other hg]
    rw [mem_cand_iff] at h
    exact h

/-- Conversely: an obligation present after `add_obligation` is either one
that was there before, or a conjunct of the formula just added. -/
theorem mem_cand_addObligation_cases {fs : Frames L S} {f g : S.Frm}
    {φ ψ : L.Form} (h : ψ ∈ cand (addObligation L fs f φ) g) :
    ψ ∈ cand fs g ∨ (g = f ∧ ψ ∈ L.conjuncts φ) := by
  by_cases hg : g = f
  · subst hg
    rw [addObligation, mem_cand_iff, setFrame_same] at h
    rw [mem_cand_iff]
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · rcases List.mem_append.1 h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨rfl, h⟩
  · rw [addObligation, mem_cand_iff, setFrame_other hg] at h
    rw [mem_cand_iff]
    exact Or.inl h

/-- `workt` — `solver_types.h:188-204`.

    struct workt
    {
      using patht = std::vector<frame_reft>;
      frame_reft frame;
      exprt invariant;
      patht path;
    };

`path` carries two things: the frames the obligation was derived through,
which is what the `loop_limit` test counts and what the counterexample trace
walks, and -- through its length -- the number that distinguishes the uses of
one constraint when `propagate` renames its nondeterminism symbols apart
(assumption A5 in `README.md`). -/
structure Work (L : Lang) (S : Sys L) where
  frame : S.Frm
  invariant : L.Form
  path : List S.Frm

/-- `propertyt::statust` — `solver_types.h:160`.

    using statust = enum { UNKNOWN, PASS, REFUTED, ERROR, DROPPED };

`UNKNOWN` is the initial value; `ERROR` is set by nothing in the solver (it
exists for the caller), which is why `Proof/Report.lean` can prove that the
solver leaves no property `UNKNOWN` but says nothing about `ERROR`. -/
inductive Status where
  | unknown
  | pass
  | refuted
  | error
  | dropped
  deriving DecidableEq, Repr

/-- `propertyt` — `solver_types.h:138-182`.  A property is the constraint
`∀ς . Sxx(ς) ⇒ p(ς)` that `find_properties` recognised, plus the verdict.

`propertyt::trace` is modelled by `witness`: the work item the base case
failed on and the initial state the oracle returned, which is exactly the
input `counterexample()` builds the printed trace from.  `source_location`,
`property_id` and the timing fields are out of scope. -/
structure Property (L : Lang) (S : Sys L) where
  frame : S.Frm
  condition : L.Form
  status : Status
  witness : Option (Work L S × L.State) := none

end ChcSolver
