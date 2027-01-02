/-
Module: What one propagation can and cannot do

Structural facts about `handle` and `propFold` (`Impl/Propagate.lean`): the
frames only grow, the queue only grows at the head, `dropped` only grows at
the tail, and every *new* entry in any of the three comes from one incoming
edge of the frame being propagated.  No semantics here; `Proof/Closure.lean`
and `Proof/Chain.lean` use these to carry their invariants across a
propagation.
-/

import ChcSolver.Impl.Inductiveness

set_option autoImplicit false

namespace ChcSolver

attribute [local instance] Classical.propDecidable

variable {L : Lang} {S : Sys L}

/-! ### One obligation -/

theorem handle_obligOnly (O : Oracle L) (ll : Nat) (w : Work L S) (g : S.Frm)
    (φ : L.Form) (st : PropState L S) :
    ObligOnly st.frames (handle L O ll w g φ st).frames := by
  rcases handle_cases O ll w g φ st with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
  · rw [he]; exact ObligOnly.refl _
  · rw [he]; exact ObligOnly.refl _
  · rw [he]; exact obligOnly_addObligation st.frames g φ

theorem handle_grows (O : Oracle L) (ll : Nat) (w : Work L S) (g : S.Frm)
    (φ : L.Form) (st : PropState L S) :
    Grows st.frames (handle L O ll w g φ st).frames :=
  (handle_obligOnly O ll w g φ st).grows

theorem handle_dropped_append (O : Oracle L) (ll : Nat) (w : Work L S)
    (g : S.Frm) (φ : L.Form) (st : PropState L S) :
    ∃ l, (handle L O ll w g φ st).dropped = st.dropped ++ l := by
  rcases handle_cases O ll w g φ st with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
  · exact ⟨[], by rw [he]; simp⟩
  · exact ⟨[⟨g, φ, w.path⟩], by rw [he]⟩
  · exact ⟨[], by rw [he]; simp⟩

theorem handle_queue_sub (O : Oracle L) (ll : Nat) (w : Work L S) (g : S.Frm)
    (φ : L.Form) (st : PropState L S) {x : Work L S} (h : x ∈ st.queue) :
    x ∈ (handle L O ll w g φ st).queue := by
  rcases handle_cases O ll w g φ st with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
  · rw [he]; exact h
  · rw [he]; exact h
  · rw [he]; exact List.mem_cons_of_mem _ h

theorem handle_queue_mem (O : Oracle L) (ll : Nat) (w : Work L S) (g : S.Frm)
    (φ : L.Form) (st : PropState L S) {x : Work L S}
    (h : x ∈ (handle L O ll w g φ st).queue) :
    x ∈ st.queue ∨ x = ⟨g, φ, w.path ++ [g]⟩ := by
  rcases handle_cases O ll w g φ st with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
  · rw [he] at h; exact Or.inl h
  · rw [he] at h; exact Or.inl h
  · rw [he] at h
    rcases List.mem_cons.1 h with heq | hrest
    · exact Or.inr heq
    · exact Or.inl hrest

theorem handle_dropped_mem (O : Oracle L) (ll : Nat) (w : Work L S)
    (g : S.Frm) (φ : L.Form) (st : PropState L S) {x : Work L S}
    (h : x ∈ (handle L O ll w g φ st).dropped) :
    x ∈ st.dropped ∨ x = ⟨g, φ, w.path⟩ := by
  obtain ⟨l, hl⟩ := handle_dropped_append O ll w g φ st
  rw [hl] at h
  rcases List.mem_append.1 h with h' | h'
  · exact Or.inl h'
  · rcases handle_cases O ll w g φ st with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
    · rw [he] at hl
      have : l = [] := by
        have h2 := hl
        simp at h2
        exact h2
      rw [this] at h'
      exact absurd h' List.not_mem_nil
    · rw [he] at hl
      have : l = [⟨g, φ, w.path⟩] := by
        have h2 : st.dropped ++ [(⟨g, φ, w.path⟩ : Work L S)] = st.dropped ++ l := hl
        exact (List.append_cancel_left h2).symm
      rw [this] at h'
      rcases List.mem_cons.1 h' with heq | hrest
      · exact Or.inr heq
      · exact absurd hrest List.not_mem_nil
    · rw [he] at hl
      have : l = [] := by
        have h2 := hl
        simp at h2
        exact h2
      rw [this] at h'
      exact absurd h' List.not_mem_nil

/-- A new candidate formula in a frame comes with a work item in the queue
that implies it: `add_obligation` and `queue.emplace_back` happen in the same
branch of the `propagator`. -/
theorem handle_cand_mem (O : Oracle L) (ll : Nat) (w : Work L S) (g : S.Frm)
    (φ : L.Form) (st : PropState L S) {f : S.Frm} {ψ : L.Form}
    (h : ψ ∈ cand (handle L O ll w g φ st).frames f) :
    ψ ∈ cand st.frames f ∨
      (f = g ∧ ψ ∈ L.conjuncts φ ∧
        (⟨g, φ, w.path ++ [g]⟩ : Work L S) ∈ (handle L O ll w g φ st).queue) := by
  rcases handle_cases O ll w g φ st with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
  · rw [he] at h; exact Or.inl h
  · rw [he] at h; exact Or.inl h
  · rw [he] at h
    rcases mem_cand_addObligation_cases h with h' | ⟨hfg, hc⟩
    · exact Or.inl h'
    · refine Or.inr ⟨hfg, hc, ?_⟩
      rw [he]
      exact List.mem_cons_self ..

/-! ### The loop over a frame's incoming edges -/

theorem propFold_obligOnly (O : Oracle L) (ll : Nat) (w : Work L S) :
    ∀ (es : List (Edge L S.Frm)) (st : PropState L S),
      ObligOnly st.frames (propFold L O ll w es st).frames := by
  intro es
  induction es with
  | nil => intro st; rw [propFold]; exact ObligOnly.refl _
  | cons e rest ih =>
    intro st
    rw [propFold]
    cases heo : edgeObligation L w e with
    | none => dsimp only; exact ih st
    | some gφ =>
      dsimp only
      exact ObligOnly.trans (handle_obligOnly O ll w gφ.1 gφ.2 st)
        (ih (handle L O ll w gφ.1 gφ.2 st))

theorem propFold_grows (O : Oracle L) (ll : Nat) (w : Work L S)
    (es : List (Edge L S.Frm)) (st : PropState L S) :
    Grows st.frames (propFold L O ll w es st).frames :=
  (propFold_obligOnly O ll w es st).grows

theorem propFold_queue_sub (O : Oracle L) (ll : Nat) (w : Work L S) :
    ∀ (es : List (Edge L S.Frm)) (st : PropState L S) {x : Work L S},
      x ∈ st.queue → x ∈ (propFold L O ll w es st).queue := by
  intro es
  induction es with
  | nil => intro st x h; rw [propFold]; exact h
  | cons e rest ih =>
    intro st x h
    rw [propFold]
    cases heo : edgeObligation L w e with
    | none => dsimp only; exact ih st h
    | some gφ =>
      dsimp only
      exact ih _ (handle_queue_sub O ll w gφ.1 gφ.2 st h)

theorem propFold_dropped_append (O : Oracle L) (ll : Nat) (w : Work L S) :
    ∀ (es : List (Edge L S.Frm)) (st : PropState L S),
      ∃ l, (propFold L O ll w es st).dropped = st.dropped ++ l := by
  intro es
  induction es with
  | nil => intro st; exact ⟨[], by rw [propFold]; simp⟩
  | cons e rest ih =>
    intro st
    rw [propFold]
    cases heo : edgeObligation L w e with
    | none => dsimp only; exact ih st
    | some gφ =>
      dsimp only
      obtain ⟨l1, h1⟩ := handle_dropped_append O ll w gφ.1 gφ.2 st
      obtain ⟨l2, h2⟩ := ih (handle L O ll w gφ.1 gφ.2 st)
      refine ⟨l1 ++ l2, ?_⟩
      rw [h2, h1, List.append_assoc]

/-- If nothing was dropped by the end, nothing was dropped on the way: the
`dropped` vector only ever grows. -/
theorem propFold_dropped_nil_mid (O : Oracle L) (ll : Nat) (w : Work L S)
    (es : List (Edge L S.Frm)) (st : PropState L S)
    (h : (propFold L O ll w es st).dropped = []) : st.dropped = [] := by
  obtain ⟨l, hl⟩ := propFold_dropped_append O ll w es st
  rw [hl] at h
  exact List.append_eq_nil_iff.1 h |>.1

/-- Every item that ends up in the queue was either there before, or was
pushed by one incoming edge. -/
theorem propFold_queue_mem (O : Oracle L) (ll : Nat) (w : Work L S) :
    ∀ (es : List (Edge L S.Frm)) (st : PropState L S) {x : Work L S},
      x ∈ (propFold L O ll w es st).queue →
        x ∈ st.queue ∨
          ∃ e ∈ es, ∃ g φ, edgeObligation L w e = some (g, φ) ∧
            x = ⟨g, φ, w.path ++ [g]⟩ := by
  intro es
  induction es with
  | nil => intro st x h; rw [propFold] at h; exact Or.inl h
  | cons e rest ih =>
    intro st x h
    rw [propFold] at h
    cases heo : edgeObligation L w e with
    | none =>
      simp only [heo] at h
      rcases ih st h with h' | ⟨e', he', g, φ, hgφ, hx⟩
      · exact Or.inl h'
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', g, φ, hgφ, hx⟩
    | some gφ =>
      simp only [heo] at h
      rcases ih (handle L O ll w gφ.1 gφ.2 st) h with h' | ⟨e', he', g, φ, hgφ, hx⟩
      · rcases handle_queue_mem O ll w gφ.1 gφ.2 st h' with h'' | h''
        · exact Or.inl h''
        · exact Or.inr ⟨e, List.mem_cons_self .., gφ.1, gφ.2, heo, h''⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', g, φ, hgφ, hx⟩

/-- …and likewise for `dropped`, except that a dropped item keeps the
unextended path (`dropped.emplace_back(frame_ref, invariant, path)`). -/
theorem propFold_dropped_mem (O : Oracle L) (ll : Nat) (w : Work L S) :
    ∀ (es : List (Edge L S.Frm)) (st : PropState L S) {x : Work L S},
      x ∈ (propFold L O ll w es st).dropped →
        x ∈ st.dropped ∨
          ∃ e ∈ es, ∃ g φ, edgeObligation L w e = some (g, φ) ∧
            x = ⟨g, φ, w.path⟩ := by
  intro es
  induction es with
  | nil => intro st x h; rw [propFold] at h; exact Or.inl h
  | cons e rest ih =>
    intro st x h
    rw [propFold] at h
    cases heo : edgeObligation L w e with
    | none =>
      simp only [heo] at h
      rcases ih st h with h' | ⟨e', he', g, φ, hgφ, hx⟩
      · exact Or.inl h'
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', g, φ, hgφ, hx⟩
    | some gφ =>
      simp only [heo] at h
      rcases ih (handle L O ll w gφ.1 gφ.2 st) h with h' | ⟨e', he', g, φ, hgφ, hx⟩
      · rcases handle_dropped_mem O ll w gφ.1 gφ.2 st h' with h'' | h''
        · exact Or.inl h''
        · exact Or.inr ⟨e, List.mem_cons_self .., gφ.1, gφ.2, heo, h''⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', g, φ, hgφ, hx⟩

/-- Every new candidate formula in a frame comes with a queue item that
implies it. -/
theorem propFold_cand_mem (O : Oracle L) (ll : Nat) (w : Work L S) :
    ∀ (es : List (Edge L S.Frm)) (st : PropState L S) {f : S.Frm} {ψ : L.Form},
      ψ ∈ cand (propFold L O ll w es st).frames f →
        ψ ∈ cand st.frames f ∨
          ∃ φ, ψ ∈ L.conjuncts φ ∧
            (⟨f, φ, w.path ++ [f]⟩ : Work L S) ∈
              (propFold L O ll w es st).queue := by
  intro es
  induction es with
  | nil => intro st f ψ h; rw [propFold] at h; exact Or.inl h
  | cons e rest ih =>
    intro st f ψ h
    rw [propFold] at h
    cases heo : edgeObligation L w e with
    | none =>
      simp only [heo] at h
      rcases ih st h with h' | ⟨φ, hc, hq⟩
      · exact Or.inl h'
      · refine Or.inr ⟨φ, hc, ?_⟩
        rw [propFold]
        simp only [heo]
        exact hq
    | some gφ =>
      simp only [heo] at h
      rcases ih (handle L O ll w gφ.1 gφ.2 st) h with h' | ⟨φ, hc, hq⟩
      · rcases handle_cand_mem O ll w gφ.1 gφ.2 st h' with h'' | ⟨hfg, hc, hqm⟩
        · exact Or.inl h''
        · refine Or.inr ⟨gφ.2, hc, ?_⟩
          rw [propFold]
          simp only [heo]
          rw [hfg]
          exact propFold_queue_sub O ll w rest _ hqm
      · refine Or.inr ⟨φ, hc, ?_⟩
        rw [propFold]
        simp only [heo]
        exact hq

/-! ### The same, for `propagate` as a whole -/

theorem propagateWork_grows (O : Oracle L) (ll : Nat) (w : Work L S)
    (st : PropState L S) :
    Grows st.frames (propagateWork L O ll w st).frames :=
  propFold_grows O ll w (S.edges w.frame) st

theorem propagateWork_queue_sub (O : Oracle L) (ll : Nat) (w : Work L S)
    (st : PropState L S) {x : Work L S} (h : x ∈ st.queue) :
    x ∈ (propagateWork L O ll w st).queue :=
  propFold_queue_sub O ll w (S.edges w.frame) st h

theorem propagateWork_cand_mem (O : Oracle L) (ll : Nat) (w : Work L S)
    (st : PropState L S) {f : S.Frm} {ψ : L.Form}
    (h : ψ ∈ cand (propagateWork L O ll w st).frames f) :
    ψ ∈ cand st.frames f ∨
      ∃ φ, ψ ∈ L.conjuncts φ ∧
        (⟨f, φ, w.path ++ [f]⟩ : Work L S) ∈ (propagateWork L O ll w st).queue :=
  propFold_cand_mem O ll w (S.edges w.frame) st h

theorem propagateWork_dropped_mem (O : Oracle L) (ll : Nat) (w : Work L S)
    (st : PropState L S) {x : Work L S}
    (h : x ∈ (propagateWork L O ll w st).dropped) :
    x ∈ st.dropped ∨
      ∃ e ∈ S.edges w.frame, ∃ g φ, edgeObligation L w e = some (g, φ) ∧
        x = ⟨g, φ, w.path⟩ :=
  propFold_dropped_mem O ll w (S.edges w.frame) st h

theorem propagateWork_queue_mem (O : Oracle L) (ll : Nat) (w : Work L S)
    (st : PropState L S) {x : Work L S}
    (h : x ∈ (propagateWork L O ll w st).queue) :
    x ∈ st.queue ∨
      ∃ e ∈ S.edges w.frame, ∃ g φ, edgeObligation L w e = some (g, φ) ∧
        x = ⟨g, φ, w.path ++ [g]⟩ :=
  propFold_queue_mem O ll w (S.edges w.frame) st h

/-! ### One iteration of the queue loop -/

theorem propagateWork_obligOnly (O : Oracle L) (ll : Nat) (w : Work L S)
    (st : PropState L S) :
    ObligOnly st.frames (propagateWork L O ll w st).frames :=
  propFold_obligOnly O ll w (S.edges w.frame) st

/-- An iteration that continues only adds obligations. -/
theorem oneStep_more_obligOnly (O : Oracle L) (ll : Nat)
    {st st' : LoopState L S} (h : oneStep L O ll st = StepResult.more st') :
    ObligOnly st.frames st'.frames := by
  rw [oneStep] at h
  cases hq : st.queue with
  | nil => simp only [hq] at h; exact absurd h (by simp)
  | cons w rest =>
    simp only [hq] at h
    cases hc : counterexampleFound L O w with
    | some s => simp only [hc] at h; exact absurd h (by simp)
    | none =>
      simp only [hc, afterPropagate] at h
      cases hd : (propagateWork L O ll w ⟨st.frames, rest, []⟩).dropped with
      | cons d rest' => simp only [hd] at h; exact absurd h (by simp)
      | nil =>
        simp only [hd] at h
        have hf : st'.frames =
            (propagateWork L O ll w ⟨st.frames, rest, []⟩).frames := by
          injection h with h; rw [← h]
        rw [hf]
        exact propagateWork_obligOnly O ll w ⟨st.frames, rest, []⟩

theorem reaches_obligOnly (O : Oracle L) (ll : Nat) {st st' : LoopState L S}
    (h : Reaches L O ll st st') : ObligOnly st.frames st'.frames := by
  induction h with
  | refl st => exact ObligOnly.refl _
  | more hstep _ ih => exact ObligOnly.trans (oneStep_more_obligOnly O ll hstep) ih

/-- The queue is empty exactly when the loop reports `INDUCTIVE`, and then the
frames are the ones the last iteration left. -/
theorem oneStep_done (O : Oracle L) (ll : Nat) {st : LoopState L S}
    {fs : Frames L S} (h : oneStep L O ll st = StepResult.done fs) :
    st.queue = [] ∧ fs = st.frames := by
  rw [oneStep] at h
  cases hq : st.queue with
  | nil =>
    simp only [hq] at h
    injection h with h
    exact ⟨rfl, h.symm⟩
  | cons w rest =>
    simp only [hq] at h
    cases hc : counterexampleFound L O w with
    | some s => simp only [hc] at h; exact absurd h (by simp)
    | none =>
      simp only [hc, afterPropagate] at h
      cases hd : (propagateWork L O ll w ⟨st.frames, rest, []⟩).dropped with
      | cons d rest' => simp only [hd] at h; exact absurd h (by simp)
      | nil => simp only [hd] at h; exact absurd h (by simp)

/-- A base-case failure happens on the item at the head of the queue, and
leaves the frames alone. -/
theorem oneStep_baseFail (O : Oracle L) (ll : Nat) {st : LoopState L S}
    {w : Work L S} {s : L.State} {fs : Frames L S}
    (h : oneStep L O ll st = StepResult.baseFail w s fs) :
    (∃ rest, st.queue = w :: rest) ∧ fs = st.frames ∧
      counterexampleFound L O w = some s := by
  rw [oneStep] at h
  cases hq : st.queue with
  | nil => simp only [hq] at h; exact absurd h (by simp)
  | cons w' rest =>
    simp only [hq] at h
    cases hc : counterexampleFound L O w' with
    | none =>
      simp only [hc, afterPropagate] at h
      cases hd : (propagateWork L O ll w' ⟨st.frames, rest, []⟩).dropped with
      | cons d rest' => simp only [hd] at h; exact absurd h (by simp)
      | nil => simp only [hd] at h; exact absurd h (by simp)
    | some s' =>
      simp only [hc] at h
      injection h with hw hs hf
      subst hw; subst hs
      exact ⟨⟨rest, rfl⟩, hf.symm, hc⟩

/-- A step-case failure returns the first dropped item, which came from one
incoming edge of the item at the head of the queue. -/
theorem oneStep_stepFail (O : Oracle L) (ll : Nat) {st : LoopState L S}
    {d : Work L S} {fs : Frames L S}
    (h : oneStep L O ll st = StepResult.stepFail d fs) :
    ∃ w rest, st.queue = w :: rest ∧ ObligOnly st.frames fs ∧
      d ∈ (propagateWork L O ll w ⟨st.frames, rest, []⟩).dropped := by
  rw [oneStep] at h
  cases hq : st.queue with
  | nil => simp only [hq] at h; exact absurd h (by simp)
  | cons w rest =>
    simp only [hq] at h
    cases hc : counterexampleFound L O w with
    | some s => simp only [hc] at h; exact absurd h (by simp)
    | none =>
      simp only [hc, afterPropagate] at h
      cases hd : (propagateWork L O ll w ⟨st.frames, rest, []⟩).dropped with
      | nil => simp only [hd] at h; exact absurd h (by simp)
      | cons d' rest' =>
        simp only [hd] at h
        injection h with hd1 hf
        subst hd1
        refine ⟨w, rest, rfl, ?_, ?_⟩
        · rw [← hf]
          exact propagateWork_obligOnly O ll w ⟨st.frames, rest, []⟩
        · rw [hd]; exact List.mem_cons_self ..

end ChcSolver
