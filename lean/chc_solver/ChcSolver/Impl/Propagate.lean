/-
Module: Subsumption, the base-case query, and one backward propagation step

Models `src/cprover/inductiveness.cpp:34-93` (`is_subsumed`),
`src/cprover/counterexample_found.cpp:192-241` (`counterexample_found`),
`src/cprover/inductiveness.cpp:135-218` (the `propagator` lambda) and
`src/cprover/propagate.cpp:33-123` (`propagate`).

    bool is_subsumed(a1, a2, a3, b, address_taken, verbose, ns)
    {
      if(b == true)
        return true; // anything subsumes 'true'
      if(a1.find(false_exprt()) != a1.end())
        return true; // 'false' subsumes anything
      if(a1.find(b) != a1.end())
        return true; // b is subsumed by a conjunct in a
      ...
      for(auto &a_conjunct : a1) axioms << a_conjunct;
      for(auto &a_conjunct : a2) axioms << a_conjunct;
      for(auto &a_conjunct : a3) axioms << a_conjunct;
      axioms.set_to_false(b);
      axioms.emit();
      switch(solver()) { ... }
    }

    void propagate(frames, work, address_taken, verbose, ns, propagator)
    {
      auto &f = frames[work.frame.index];
      for(const auto &original_implication : f.implications)
      {
        const auto implication =
          original_implication.renamed(work.path.size());
        auto &next_state = implication.rhs.arguments().front();
        auto lambda_expr = lambda_exprt({state_expr()}, work.invariant);
        auto instance = lambda_expr.instantiate({next_state});
        auto simplified1 = simplify_state_expr(instance, address_taken, ns);
        auto simplified1a = simplify_state_expr(simplified1, address_taken, ns);
        if(simplified1 != simplified1a) { ... abort(); }
        auto simplified2 = simplify_expr(simplified1, ns);
        if(implication.lhs.id() == ID_function_application)
        {
          // Sxx(ς) ⇒ Syy(ς[update])
          auto &state = to_symbol_expr(
            to_function_application_expr(implication.lhs).function());
          propagator(state, simplified2, work.path);
        }
        else if(
          implication.lhs.id() == ID_and &&
          to_and_expr(implication.lhs).op0().id() == ID_function_application)
        {
          // Sxx(ς) ∧ ς(COND) ⇒ Syy(ς)
          auto &function_application = ...;
          auto &state = to_symbol_expr(function_application.function());
          auto cond1 = to_and_expr(implication.lhs).op1();
          auto cond2 = implies_exprt(cond1, simplified2);
          auto simplified = simplify_expr(cond2, ns);
          propagator(state, simplified, work.path);
        }
      }
    }

    // inductiveness.cpp, the propagator
    auto frame_ref = find_frame(frame_map, symbol);
    auto &f = frames[frame_ref.index];
    if(invariant == true) { /* trivial */ }
    else if(is_subsumed(f.invariants_set, f.obligations_set,
                        f.auxiliaries_set, invariant, ...)) { /* subsumed */ }
    else if(count_frame(path, frame_ref) > solver_options.loop_limit)
      dropped.emplace_back(frame_ref, invariant, path);
    else
    {
      frames[frame_ref.index].add_obligation(invariant);
      auto new_path = path;
      new_path.push_back(frame_ref);
      queue.emplace_back(f.ref, std::move(invariant), std::move(new_path));
    }

Modelling notes.

* `implicationt::renamed` is not modelled, and is what licenses the model's
  reading of an edge as a deterministic state update at all: it renames the
  symbols the constraint quantifies over -- one per nondeterministic choice the
  instruction makes -- apart for every use of the constraint, so two uses
  cannot share a choice.  See assumption A4 in `README.md`.
* The double `simplify_state_expr` and the `abort()` on disagreement are
  **not** modelled: `Lang.inst` is one operation with a semantic
  specification.  The check turns a non-idempotent rewrite into a crash
  rather than into a wrong answer, which is why leaving it out loses no
  verdict — see "Not modelled" in `README.md`.
* An `and` left-hand side with more than two operands would lose every
  conjunct after `op1()`.  `edgeObligation` below models the engine as using
  the one condition it reads; see the audit note on `propagate.cpp:104`.
* `is_subsumed` is given `std::unordered_set`s and the model gives it lists:
  see `Impl/Frames.lean`.
-/

import ChcSolver.Impl.Frames
import ChcSolver.Util.Sum

set_option autoImplicit false

namespace ChcSolver

attribute [local instance] Classical.propDecidable

variable {L : Lang} {S : Sys L}

/-- `is_subsumed`.  The three syntactic short-cuts are kept because they are
part of what has to be sound; `Proof/Closure.lean` discharges them from
`holds_top`, `holds_bot` and membership, and only the fourth case needs the
oracle. -/
noncomputable def isSubsumed (L : Lang) (O : Oracle L)
    (a1 a2 a3 : List L.Form) (b : L.Form) : Bool :=
  if b = L.top then true
  else if L.bot ∈ a1 then true
  else if b ∈ a1 then true
  else O.query (a1 ++ a2 ++ a3) b

/-- `implication.lhs.id() == ID_initial_state` — the test
`counterexample_found.cpp:203` makes, and the initial-state predicate and
right-hand side state expression it then works with. -/
def initialOf : Edge L S.Frm → Option ((L.State → Prop) × L.Upd)
  | Edge.initial init upd => some (init, upd)
  | Edge.frame _ _ => none
  | Edge.guarded _ _ _ => none
  | Edge.other => none

theorem initialOf_eq_some {e : Edge L S.Frm} {init : L.State → Prop}
    {upd : L.Upd} (h : initialOf e = some (init, upd)) :
    e = Edge.initial init upd := by
  match e with
  | Edge.initial init' upd' =>
    rw [initialOf] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1, h.2]
  | Edge.frame _ _ => simp [initialOf] at h
  | Edge.guarded _ _ _ => simp [initialOf] at h
  | Edge.other => simp [initialOf] at h

theorem initialOf_initial (init : L.State → Prop) (upd : L.Upd) :
    initialOf (Edge.initial init upd : Edge L S.Frm) = some (init, upd) := rfl

/-- The loop of `counterexample_found` over a frame's incoming edges: the
first `initial_state(ς) ⇒ …` edge whose base-case query is satisfiable wins,
an unsatisfiable one moves on, and a non-initial edge is skipped.  The
obligation is instantiated at the edge's state expression first, so that the
query is about the state the constraint describes. -/
noncomputable def firstViolation (L : Lang) (O : Oracle L) {S : Sys L}
    (es : List (Edge L S.Frm)) (φ : L.Form) : Option L.State :=
  match es with
  | [] => none
  | e :: rest =>
    match initialOf e with
    | none => firstViolation L O rest φ
    | some (init, upd) =>
      match O.base init (L.inst upd φ) with
      | some s => some s
      | none => firstViolation L O rest φ

/-- `counterexample_found(frames, work, …)`. -/
noncomputable def counterexampleFound (L : Lang) (O : Oracle L) {S : Sys L}
    (w : Work L S) : Option L.State :=
  firstViolation L O (S.edges w.frame) w.invariant

theorem firstViolation_some {O : Oracle L} {es : List (Edge L S.Frm)}
    {φ : L.Form} {s : L.State} (h : firstViolation L O es φ = some s) :
    ∃ init upd, Edge.initial init upd ∈ es ∧
      O.base init (L.inst upd φ) = some s := by
  induction es with
  | nil => rw [firstViolation] at h; simp at h
  | cons e rest ih =>
    rw [firstViolation] at h
    cases hi : initialOf e with
    | none =>
      simp only [hi] at h
      obtain ⟨init', upd', hmem, hq⟩ := ih h
      exact ⟨init', upd', List.mem_cons_of_mem _ hmem, hq⟩
    | some iu =>
      obtain ⟨init, upd⟩ := iu
      simp only [hi] at h
      have he := initialOf_eq_some hi
      cases hb : O.base init (L.inst upd φ) with
      | some s' =>
        simp only [hb, Option.some.injEq] at h
        refine ⟨init, upd, he ▸ List.mem_cons_self .., ?_⟩
        rw [hb, h]
      | none =>
        simp only [hb] at h
        obtain ⟨init', upd', hmem, hq⟩ := ih h
        exact ⟨init', upd', List.mem_cons_of_mem _ hmem, hq⟩

theorem firstViolation_none {O : Oracle L} {es : List (Edge L S.Frm)}
    {φ : L.Form} (h : firstViolation L O es φ = none) :
    ∀ init upd, Edge.initial init upd ∈ es →
      O.base init (L.inst upd φ) = none := by
  induction es with
  | nil => intro _ _ hmem; exact absurd hmem List.not_mem_nil
  | cons e rest ih =>
    intro init upd hmem
    rw [firstViolation] at h
    rcases List.mem_cons.1 hmem with heq | hrest
    · simp only [← heq, initialOf_initial] at h
      cases hb : O.base init (L.inst upd φ) with
      | some s' => simp [hb] at h
      | none => rfl
    · cases hi : initialOf e with
      | none => simp only [hi] at h; exact ih h init upd hrest
      | some iu =>
        obtain ⟨init', upd'⟩ := iu
        simp only [hi] at h
        cases hb : O.base init' (L.inst upd' φ) with
        | some s' => simp [hb] at h
        | none => simp only [hb] at h; exact ih h init upd hrest

/-- The state the `propagator` lambda closes over: the frames it mutates, the
queue it pushes to, and the `dropped` vector. -/
structure PropState (L : Lang) (S : Sys L) where
  frames : Frames L S
  queue : List (Work L S)
  dropped : List (Work L S)

/-- The `propagator` lambda: what happens to one derived obligation `φ` at
frame `g`.  `w` is the work item being propagated, so `w.path` is the path the
obligation inherits. -/
noncomputable def handle (L : Lang) (O : Oracle L) {S : Sys L} (loopLimit : Nat)
    (w : Work L S) (g : S.Frm) (φ : L.Form) (st : PropState L S) :
    PropState L S :=
  if φ = L.top then st
  else if isSubsumed L O (st.frames g).invariants (st.frames g).obligations
      (st.frames g).auxiliaries φ = true then st
  else if loopLimit < cnt g w.path then
    { st with dropped := st.dropped ++ [⟨g, φ, w.path⟩] }
  else
    { frames := addObligation L st.frames g φ,
      queue := ⟨g, φ, w.path ++ [g]⟩ :: st.queue,
      dropped := st.dropped }

/-- The obligation one incoming edge of `w.frame` imposes on its source frame:
the pre-image of `w.invariant`.  `none` for the two left-hand sides
`propagate` does not act on. -/
noncomputable def edgeObligation (L : Lang) {S : Sys L} (w : Work L S)
    (e : Edge L S.Frm) : Option (S.Frm × L.Form) :=
  match e with
  | Edge.frame g upd => some (g, L.inst upd w.invariant)
  | Edge.guarded g c upd => some (g, L.imp c (L.inst upd w.invariant))
  | Edge.initial _ _ => none
  | Edge.other => none

/-- `propagate`'s loop over `f.implications`. -/
noncomputable def propFold (L : Lang) (O : Oracle L) {S : Sys L}
    (loopLimit : Nat) (w : Work L S) (es : List (Edge L S.Frm))
    (st : PropState L S) : PropState L S :=
  match es with
  | [] => st
  | e :: rest =>
    match edgeObligation L w e with
    | none => propFold L O loopLimit w rest st
    | some (g, φ) => propFold L O loopLimit w rest (handle L O loopLimit w g φ st)

/-- `propagate(frames, work, …, propagator)`. -/
noncomputable def propagateWork (L : Lang) (O : Oracle L) {S : Sys L}
    (loopLimit : Nat) (w : Work L S) (st : PropState L S) : PropState L S :=
  propFold L O loopLimit w (S.edges w.frame) st

/-! ### Structural facts about one `propagator` call

These say what `handle` can do, and are the shape every proof about the queue
loop is built from. -/

/-- The three branches of the `propagator`, with the condition that selects
each.  `Proof/` never unfolds `handle`; it uses this. -/
theorem handle_cases (O : Oracle L) (loopLimit : Nat) (w : Work L S)
    (g : S.Frm) (φ : L.Form) (st : PropState L S) :
    (handle L O loopLimit w g φ st = st ∧
        (φ = L.top ∨
          isSubsumed L O (st.frames g).invariants (st.frames g).obligations
            (st.frames g).auxiliaries φ = true)) ∨
      (handle L O loopLimit w g φ st =
          { st with dropped := st.dropped ++ [⟨g, φ, w.path⟩] } ∧
        loopLimit < cnt g w.path) ∨
      (handle L O loopLimit w g φ st =
          { frames := addObligation L st.frames g φ,
            queue := ⟨g, φ, w.path ++ [g]⟩ :: st.queue,
            dropped := st.dropped } ∧
        cnt g w.path ≤ loopLimit) := by
  by_cases h1 : φ = L.top
  · exact Or.inl ⟨by simp [handle, h1], Or.inl h1⟩
  by_cases h2 : isSubsumed L O (st.frames g).invariants (st.frames g).obligations
      (st.frames g).auxiliaries φ = true
  · exact Or.inl ⟨by simp [handle, h1, h2], Or.inr h2⟩
  by_cases h3 : loopLimit < cnt g w.path
  · exact Or.inr (Or.inl ⟨by simp [handle, h1, h2, h3], h3⟩)
  · exact Or.inr (Or.inr ⟨by simp [handle, h1, h2, h3], Nat.le_of_not_lt h3⟩)

end ChcSolver
