/-
Module: The obligation queue, and why it terminates

Models `src/cprover/inductiveness.cpp:113-267` (`inductiveness_check`).

    inductiveness_resultt inductiveness_check(frames, address_taken,
      solver_options, ns, properties, property_index)
    {
      const auto frame_map = build_frame_map(frames);
      auto &property = properties[property_index];

      // add properties proven so far as auxiliaries
      for(std::size_t i = 0; i < property_index; i++)
      {
        const auto &p = properties[i];
        if(p.status == propertyt::PASS)
          frames[p.frame.index].add_auxiliary(p.condition);
      }

      std::vector<workt> queue;
      std::vector<workt> dropped;
      auto propagator = ...;                      // Impl/Propagate.lean

      // stick invariants into the queue
      for(std::size_t frame_index = 0; frame_index < frames.size(); frame_index++)
      {
        frame_reft frame_ref(frame_index);
        for(auto &cond : frames[frame_index].invariants)
          queue.emplace_back(frame_ref, cond, workt::patht{frame_ref});
      }

      // clean up the obligations
      for(auto &frame : frames)
      {
        frame.obligations.clear();
        frame.obligations_set.clear();
      }

      while(!queue.empty())
      {
        auto work = queue.back();
        queue.pop_back();

        auto counterexample_found = ::counterexample_found(
          frames, work, address_taken, solver_options.verbose, ns);

        if(counterexample_found)
        {
          property.trace = counterexample_found.value();
          return inductiveness_resultt::base_case_fail(std::move(work));
        }

        propagate(frames, work, address_taken, solver_options.verbose, ns,
                  propagator);

        // did we drop anything?
        if(!dropped.empty())
          return inductiveness_resultt::step_case_fail(std::move(dropped.front()));
      }

      // done, saturated
      return inductiveness_resultt::inductive();
    }

Modelling notes.

* `queue` is a `std::vector` used as a stack: `back()`/`pop_back()` and
  `emplace_back`.  The model's list has its *head* where the C++ has its back,
  so `handle` prepends and the seeding is reversed.  Exploration order is a
  heuristic: no theorem depends on it, which is the point.
* `dropped` is declared outside the `while` loop but checked after every
  propagation and returned from immediately, so a fresh empty `dropped` per
  propagation — what the model passes — behaves identically.
* The loop is `while(!queue.empty())` with no bound, so termination is a
  theorem, not a syntactic fact: `oneStep_more_measure` below is it, and Lean's
  termination checker *is* the proof (hw-cbmc's `doc/LEAN-FOR-EBMC.md` §5).
  The measure
  is the one the engine's own `loop_limit` test creates: each frame may occur
  at most `loop_limit + 1` times in a path, so `budget` — the unused path
  capacity, summed over frames — strictly decreases on every push, and a queue
  item with budget `k` can spawn at most `branchBound` items of budget `k - 1`.
* `property.trace` is set from the oracle's model (`counterexample`,
  `counterexample_found.cpp:106-181`); the model carries the state the oracle
  returned instead of a printed trace.  Trace *printing* is out of scope.
-/

import ChcSolver.Impl.Propagate

set_option autoImplicit false

namespace ChcSolver

attribute [local instance] Classical.propDecidable

variable {L : Lang} {S : Sys L}

/-! ### The termination measure -/

/-- Unused path capacity: how many more times each frame could still be
appended to `path` before `count_frame(path, f) > loop_limit` fires, summed
over all frames. -/
noncomputable def budget (S : Sys L) (loopLimit : Nat) (path : List S.Frm) :
    Nat :=
  sumOver (fun g => (loopLimit + 1) - cnt g path) S.elems

/-- Appending a frame that has not yet used up its capacity strictly spends
budget.  This is the only place the `loop_limit` test is used, and it is why
the engine's search is finite. -/
theorem budget_push (S : Sys L) (loopLimit : Nat) (path : List S.Frm)
    (g : S.Frm) (h : cnt g path ≤ loopLimit) :
    budget S loopLimit (path ++ [g]) < budget S loopLimit path := by
  refine sumOver_lt (fun h' => ?_) (a₀ := g) ?_ (S.complete g)
  · rw [cnt_append]
    omega
  · rw [cnt_append, cnt_singleton_self]
    omega

/-- An upper bound on the number of obligations one propagation can push: the
engine pushes at most one per incoming edge of the frame being propagated.
Summing over all frames is cruder than a maximum and just as good. -/
noncomputable def branchBound (S : Sys L) : Nat :=
  sumOver (fun f => (S.edges f).length) S.elems

theorem edges_length_le_branchBound (S : Sys L) (f : S.Frm) :
    (S.edges f).length ≤ branchBound S :=
  le_sumOver (f := fun f => (S.edges f).length) (S.complete f)

/-- Measure of one work item.  The `+ 1` makes the per-item bound
`branchBound * (b+1) ^ budget < (b+1) ^ (budget + 1)` hold with no case
analysis on whether anything was pushed. -/
noncomputable def wmeasure (S : Sys L) (loopLimit : Nat) (w : Work L S) : Nat :=
  (branchBound S + 1) ^ (budget S loopLimit w.path + 1)

/-- Measure of the obligation queue. -/
noncomputable def qmeasure (S : Sys L) (loopLimit : Nat)
    (q : List (Work L S)) : Nat :=
  sumOver (wmeasure S loopLimit) q

@[simp] theorem qmeasure_cons (S : Sys L) (loopLimit : Nat) (w : Work L S)
    (q : List (Work L S)) :
    qmeasure S loopLimit (w :: q) =
      wmeasure S loopLimit w + qmeasure S loopLimit q := rfl

/-- One `propagator` call adds at most `(b+1) ^ budget` to the queue measure. -/
theorem handle_qmeasure_le (O : Oracle L) (loopLimit : Nat) (w : Work L S)
    (g : S.Frm) (φ : L.Form) (st : PropState L S) :
    qmeasure S loopLimit (handle L O loopLimit w g φ st).queue ≤
      qmeasure S loopLimit st.queue +
        (branchBound S + 1) ^ budget S loopLimit w.path := by
  rcases handle_cases O loopLimit w g φ st with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, hle⟩
  · rw [he]; exact Nat.le_add_right _ _
  · rw [he]; exact Nat.le_add_right _ _
  · rw [he]
    have hb : budget S loopLimit (w.path ++ [g]) + 1 ≤
        budget S loopLimit w.path :=
      budget_push S loopLimit w.path g hle
    have hpow : wmeasure S loopLimit ⟨g, φ, w.path ++ [g]⟩ ≤
        (branchBound S + 1) ^ budget S loopLimit w.path := by
      rw [wmeasure]
      exact Nat.pow_le_pow_right (by omega) hb
    show qmeasure S loopLimit (⟨g, φ, w.path ++ [g]⟩ :: st.queue) ≤ _
    rw [qmeasure_cons]
    omega

/-- …so the whole loop over a frame's incoming edges adds at most one such
term per edge. -/
theorem propFold_qmeasure_le (O : Oracle L) (loopLimit : Nat) (w : Work L S)
    (es : List (Edge L S.Frm)) (st : PropState L S) :
    qmeasure S loopLimit (propFold L O loopLimit w es st).queue ≤
      qmeasure S loopLimit st.queue +
        es.length * (branchBound S + 1) ^ budget S loopLimit w.path := by
  induction es generalizing st with
  | nil => rw [propFold]; simp
  | cons e rest ih =>
    rw [propFold]
    cases heo : edgeObligation L w e with
    | none =>
      dsimp only
      have h1 := ih st
      have hmul : rest.length *
          (branchBound S + 1) ^ budget S loopLimit w.path ≤
          (e :: rest).length *
            (branchBound S + 1) ^ budget S loopLimit w.path :=
        Nat.mul_le_mul_right _ (by simp)
      omega
    | some gφ =>
      dsimp only
      have h1 := ih (handle L O loopLimit w gφ.1 gφ.2 st)
      have h2 := handle_qmeasure_le O loopLimit w gφ.1 gφ.2 st
      have h3 : (e :: rest).length *
          (branchBound S + 1) ^ budget S loopLimit w.path
          = rest.length * (branchBound S + 1) ^ budget S loopLimit w.path
            + (branchBound S + 1) ^ budget S loopLimit w.path := by
        rw [List.length_cons, Nat.succ_mul]
      omega

theorem propagateWork_qmeasure_le (O : Oracle L) (loopLimit : Nat)
    (w : Work L S) (st : PropState L S) :
    qmeasure S loopLimit (propagateWork L O loopLimit w st).queue ≤
      qmeasure S loopLimit st.queue +
        (S.edges w.frame).length *
          (branchBound S + 1) ^ budget S loopLimit w.path :=
  propFold_qmeasure_le O loopLimit w (S.edges w.frame) st

/-- Working one item off the queue strictly decreases the queue measure: the
item is removed, and what replaces it is at most `branchBound` items each one
budget cheaper. -/
theorem propagateWork_qmeasure_lt (O : Oracle L) (loopLimit : Nat)
    (w : Work L S) (fs : Frames L S) (rest : List (Work L S)) :
    qmeasure S loopLimit
        (propagateWork L O loopLimit w ⟨fs, rest, []⟩).queue <
      qmeasure S loopLimit (w :: rest) := by
  have hle : qmeasure S loopLimit
      (propagateWork L O loopLimit w ⟨fs, rest, []⟩).queue ≤
        qmeasure S loopLimit rest +
          (S.edges w.frame).length *
            (branchBound S + 1) ^ budget S loopLimit w.path :=
    propagateWork_qmeasure_le O loopLimit w ⟨fs, rest, []⟩
  have hb : (S.edges w.frame).length ≤ branchBound S :=
    edges_length_le_branchBound S w.frame
  have hpos : 0 < (branchBound S + 1) ^ budget S loopLimit w.path :=
    Nat.pow_pos (by omega)
  have hkey : (S.edges w.frame).length *
      (branchBound S + 1) ^ budget S loopLimit w.path <
      wmeasure S loopLimit w := by
    rw [wmeasure, Nat.pow_succ]
    calc (S.edges w.frame).length *
          (branchBound S + 1) ^ budget S loopLimit w.path
        ≤ branchBound S * (branchBound S + 1) ^ budget S loopLimit w.path :=
          Nat.mul_le_mul_right _ hb
      _ < (branchBound S + 1) ^ budget S loopLimit w.path *
          (branchBound S + 1) := by
          rw [Nat.mul_comm ((branchBound S + 1) ^ _)]
          exact (Nat.mul_lt_mul_right hpos).mpr (by omega)
  rw [qmeasure_cons]
  omega

/-! ### One iteration of the `while` loop -/

/-- The engine's state while the queue is being worked off: the frames and
the queue.  `dropped` is local to one propagation. -/
structure LoopState (L : Lang) (S : Sys L) where
  frames : Frames L S
  queue : List (Work L S)

/-- What one iteration can do. -/
inductive StepResult (L : Lang) (S : Sys L) where
  /-- `while(!queue.empty())` fell through: saturated. -/
  | done (frames : Frames L S)
  /-- `counterexample_found` returned a model. -/
  | baseFail (w : Work L S) (s : L.State) (frames : Frames L S)
  /-- `!dropped.empty()`. -/
  | stepFail (w : Work L S) (frames : Frames L S)
  /-- Keep going. -/
  | more (st : LoopState L S)

/-- `if(!dropped.empty()) return step_case_fail(dropped.front());` -/
def afterPropagate (r : PropState L S) : StepResult L S :=
  match r.dropped with
  | [] => StepResult.more ⟨r.frames, r.queue⟩
  | d :: _ => StepResult.stepFail d r.frames

/-- One iteration of the `while` loop. -/
noncomputable def oneStep (L : Lang) (O : Oracle L) {S : Sys L}
    (loopLimit : Nat) (st : LoopState L S) : StepResult L S :=
  match st.queue with
  | [] => StepResult.done st.frames
  | w :: rest =>
    match counterexampleFound L O w with
    | none =>
      afterPropagate (propagateWork L O loopLimit w ⟨st.frames, rest, []⟩)
    | some s => StepResult.baseFail w s st.frames

/-- The queue measure strictly decreases on every iteration that continues.
This is the termination argument of `inductiveness_check`. -/
theorem oneStep_more_measure (O : Oracle L) (loopLimit : Nat)
    {st st' : LoopState L S} (h : oneStep L O loopLimit st = StepResult.more st') :
    qmeasure S loopLimit st'.queue < qmeasure S loopLimit st.queue := by
  rw [oneStep] at h
  cases hq : st.queue with
  | nil => simp only [hq] at h; exact absurd h (by simp)
  | cons w rest =>
    simp only [hq] at h
    cases hc : counterexampleFound L O w with
    | some s => simp only [hc] at h; exact absurd h (by simp)
    | none =>
      simp only [hc, afterPropagate] at h
      cases hd : (propagateWork L O loopLimit w ⟨st.frames, rest, []⟩).dropped with
      | cons d rest' => simp only [hd] at h; exact absurd h (by simp)
      | nil =>
        simp only [hd] at h
        have hq' : st'.queue =
            (propagateWork L O loopLimit w ⟨st.frames, rest, []⟩).queue := by
          injection h with h
          rw [← h]
        rw [hq']
        exact propagateWork_qmeasure_lt O loopLimit w st.frames rest

/-- The `while` loop of `inductiveness_check`. -/
inductive InductivenessResult (L : Lang) (S : Sys L) where
  /-- `inductiveness_resultt::INDUCTIVE` -/
  | saturated
  /-- `inductiveness_resultt::BASE_CASE_FAIL`, with the state the oracle
  produced — the counterexample `property.trace` is built from. -/
  | baseCaseFail (w : Work L S) (s : L.State)
  /-- `inductiveness_resultt::STEP_CASE_FAIL` -/
  | stepCaseFail (w : Work L S)

-- The `match h : …` binder is only used by `decreasing_by`, which the
-- unused-variable linter does not see.
set_option linter.unusedVariables false in
noncomputable def run (L : Lang) (O : Oracle L) {S : Sys L} (loopLimit : Nat)
    (st : LoopState L S) : InductivenessResult L S × Frames L S :=
  match h : oneStep L O loopLimit st with
  | StepResult.done fs => (InductivenessResult.saturated, fs)
  | StepResult.baseFail w s fs => (InductivenessResult.baseCaseFail w s, fs)
  | StepResult.stepFail w fs => (InductivenessResult.stepCaseFail w, fs)
  | StepResult.more st' => run L O loopLimit st'
termination_by qmeasure S loopLimit st.queue
decreasing_by exact oneStep_more_measure O loopLimit h

/-- Unfolding `run` at a continuing iteration. -/
theorem run_more (O : Oracle L) (loopLimit : Nat) {st st' : LoopState L S}
    (h : oneStep L O loopLimit st = StepResult.more st') :
    run L O loopLimit st = run L O loopLimit st' := by
  rw [run, h]

/-- Iterations that continue, as a relation: the states the `while` loop
passes through.  Invariants are proved by induction along this, which keeps
every proof in `Proof/` free of well-founded recursion. -/
inductive Reaches (L : Lang) (O : Oracle L) {S : Sys L} (loopLimit : Nat) :
    LoopState L S → LoopState L S → Prop where
  | refl (st : LoopState L S) : Reaches L O loopLimit st st
  | more {st st' st'' : LoopState L S}
      (h : oneStep L O loopLimit st = StepResult.more st')
      (hr : Reaches L O loopLimit st' st'') : Reaches L O loopLimit st st''

/-- `run` returns the verdict of the last iteration, and that iteration's
state is reached from the initial one. -/
theorem run_spec (O : Oracle L) (loopLimit : Nat) (st : LoopState L S) :
    ∃ stf, Reaches L O loopLimit st stf ∧
      ((∃ fs, oneStep L O loopLimit stf = StepResult.done fs ∧
          run L O loopLimit st = (InductivenessResult.saturated, fs)) ∨
       (∃ w s fs, oneStep L O loopLimit stf = StepResult.baseFail w s fs ∧
          run L O loopLimit st = (InductivenessResult.baseCaseFail w s, fs)) ∨
       (∃ w fs, oneStep L O loopLimit stf = StepResult.stepFail w fs ∧
          run L O loopLimit st = (InductivenessResult.stepCaseFail w, fs))) := by
  refine run.induct L O loopLimit
    (motive := fun st => ∃ stf, Reaches L O loopLimit st stf ∧
      ((∃ fs, oneStep L O loopLimit stf = StepResult.done fs ∧
          run L O loopLimit st = (InductivenessResult.saturated, fs)) ∨
       (∃ w s fs, oneStep L O loopLimit stf = StepResult.baseFail w s fs ∧
          run L O loopLimit st = (InductivenessResult.baseCaseFail w s, fs)) ∨
       (∃ w fs, oneStep L O loopLimit stf = StepResult.stepFail w fs ∧
          run L O loopLimit st = (InductivenessResult.stepCaseFail w, fs))))
    ?_ ?_ ?_ ?_ st
  · intro x fs h
    exact ⟨x, Reaches.refl x, Or.inl ⟨fs, h, by rw [run, h]⟩⟩
  · intro x w s fs h
    exact ⟨x, Reaches.refl x, Or.inr (Or.inl ⟨w, s, fs, h, by rw [run, h]⟩)⟩
  · intro x w fs h
    exact ⟨x, Reaches.refl x, Or.inr (Or.inr ⟨w, fs, h, by rw [run, h]⟩)⟩
  · intro x st' h ih
    obtain ⟨stf, hreach, hres⟩ := ih
    refine ⟨stf, Reaches.more h hreach, ?_⟩
    rw [run_more O loopLimit h]
    exact hres

/-! ### Seeding and auxiliaries -/

/-- The initial queue: every frame's candidate invariants, each with the
one-element path `{frame}`.  Reversed because the model's head is the C++
vector's back. -/
noncomputable def seedQueue (fs : Frames L S) : List (Work L S) :=
  (S.elems.flatMap fun f => (fs f).invariants.map fun c => ⟨f, c, [f]⟩).reverse

theorem mem_seedQueue {fs : Frames L S} {w : Work L S}
    (h : w ∈ seedQueue fs) :
    w.invariant ∈ (fs w.frame).invariants ∧ w.path = [w.frame] := by
  rw [seedQueue, List.mem_reverse, List.mem_flatMap] at h
  obtain ⟨f, _, hmem⟩ := h
  rw [List.mem_map] at hmem
  obtain ⟨c, hc, heq⟩ := hmem
  subst heq
  exact ⟨hc, rfl⟩

theorem mem_seedQueue_of {fs : Frames L S} {f : S.Frm} {c : L.Form}
    (h : c ∈ (fs f).invariants) : (⟨f, c, [f]⟩ : Work L S) ∈ seedQueue fs := by
  rw [seedQueue, List.mem_reverse, List.mem_flatMap]
  exact ⟨f, S.complete f, List.mem_map.2 ⟨c, h, rfl⟩⟩

/-- `for(i < property_index) if(properties[i].status == PASS)
frames[p.frame.index].add_auxiliary(p.condition);` — the already proved
properties are *assumed* in this run. -/
noncomputable def addAuxiliaries (L : Lang) {S : Sys L}
    (props : List (Property L S)) (fs : Frames L S) : Frames L S :=
  props.foldl
    (fun fs p => if p.status = Status.pass then
      addAuxiliary L fs p.frame p.condition else fs) fs

/-- `inductiveness_check`. -/
noncomputable def inductivenessCheck (L : Lang) (O : Oracle L) {S : Sys L}
    (loopLimit : Nat) (props : List (Property L S)) (fs : Frames L S) :
    InductivenessResult L S × Frames L S :=
  let fs' := clearObligations (addAuxiliaries L props fs)
  run L O loopLimit ⟨fs', seedQueue fs'⟩

end ChcSolver
