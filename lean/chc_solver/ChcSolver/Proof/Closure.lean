/-
Module: Why `INDUCTIVE` means the property holds

The engine reports `PASS` when the obligation queue runs dry.  This module
shows that a dry queue means the formulas left in the frames form an
inductive invariant of the CHC system, and that an inductive invariant implies
the property — so `SUCCESS` is sound.

The argument in one paragraph.  Every formula a frame claims was, at some
point, the head of the queue; when it was popped, two things happened: the
base-case query was asked for every incoming `initial_state` edge and came
back unsatisfiable, and for every other incoming edge its pre-image was
either trivially `true`, or entailed by the source frame's context, or added
to the source frame (and pushed onto the queue, so the same argument applies
to it).  `Inv` below is that statement, as an invariant of the loop; `Reach`
is then an induction over the derivation of a reachable state.

One hypothesis carries real weight and is not provable here: `Recognised S`,
that no constraint has a left-hand side `propagate` ignores.  It is discussed
in `Spec/System.lean` and in `README.md`.
-/

import ChcSolver.Proof.PropagateFacts

set_option autoImplicit false

namespace ChcSolver

attribute [local instance] Classical.propDecidable

variable {L : Lang} {S : Sys L}

/-! ### Entailment from a frame's context -/

/-- `ψ` follows from everything frame `g` has to offer: its candidate
invariant, its inferred obligations and its auxiliary facts.  This is exactly
the conjunction `is_subsumed` is given. -/
def EntailedBy (L : Lang) {S : Sys L} (fs : Frames L S) (g : S.Frm)
    (ψ : L.Form) : Prop :=
  ∀ s, (∀ γ ∈ ctx fs g, L.holds γ s) → L.holds ψ s

theorem EntailedBy.mono {fs fs' : Frames L S} (h : Grows fs fs') {g : S.Frm}
    {ψ : L.Form} (he : EntailedBy L fs g ψ) : EntailedBy L fs' g ψ :=
  fun s hall => he s fun γ hγ => hall γ (h g γ hγ)

/-- `φ` is discharged at frame `f`: it holds in the initial states of `f`, and
along every incoming edge it follows from the source frame's context.  A
frame-indexed family of discharged formulas is an inductive invariant. -/
def Discharged (L : Lang) {S : Sys L} (fs : Frames L S) (f : S.Frm)
    (φ : L.Form) : Prop :=
  (∀ init upd, Edge.initial init upd ∈ S.edges f →
    ∀ s, init s → L.holds φ (L.apply upd s)) ∧
  (∀ (g : S.Frm) upd, Edge.frame g upd ∈ S.edges f →
    EntailedBy L fs g (L.inst upd φ)) ∧
  (∀ (g : S.Frm) c upd, Edge.guarded g c upd ∈ S.edges f →
    EntailedBy L fs g (L.imp c (L.inst upd φ)))

theorem Discharged.mono {fs fs' : Frames L S} (h : Grows fs fs') {f : S.Frm}
    {φ : L.Form} (hd : Discharged L fs f φ) : Discharged L fs' f φ :=
  ⟨hd.1, fun g upd he => (hd.2.1 g upd he).mono h,
    fun g c upd he => (hd.2.2 g c upd he).mono h⟩

/-- Anything a discharged formula implies is discharged too.  This is what
lets the model discharge the *conjuncts* `add_obligation` stores while the
queue carries the unsplit formula. -/
theorem Discharged.weaken {fs : Frames L S} {f : S.Frm} {φ ψ : L.Form}
    (himp : ∀ s, L.holds φ s → L.holds ψ s) (hd : Discharged L fs f φ) :
    Discharged L fs f ψ := by
  refine ⟨fun init upd he s hs => himp _ (hd.1 init upd he s hs), ?_, ?_⟩
  · intro g upd he s hall
    have h1 := hd.2.1 g upd he s hall
    rw [L.holds_inst] at h1
    rw [L.holds_inst]
    exact himp _ h1
  · intro g c upd he s hall
    have h1 := hd.2.2 g c upd he s hall
    rw [L.holds_imp] at h1
    rw [L.holds_imp]
    intro hc
    have h2 := h1 hc
    rw [L.holds_inst] at h2
    rw [L.holds_inst]
    exact himp _ h2

/-! ### The three short-cuts and the solver call in `is_subsumed` -/

theorem isSubsumed_sound (O : Oracle L) (a1 a2 a3 : List L.Form) (b : L.Form)
    (h : isSubsumed L O a1 a2 a3 b = true) (s : L.State)
    (h1 : ∀ γ ∈ a1, L.holds γ s) (h2 : ∀ γ ∈ a2, L.holds γ s)
    (h3 : ∀ γ ∈ a3, L.holds γ s) : L.holds b s := by
  by_cases hb : b = L.top
  · rw [hb]; exact L.holds_top s
  by_cases hfalse : L.bot ∈ a1
  · exact absurd (h1 _ hfalse) (L.holds_bot s)
  by_cases hmem : b ∈ a1
  · exact h1 _ hmem
  · rw [isSubsumed] at h
    simp only [hb, hfalse, hmem, ite_false] at h
    refine O.query_sound _ _ h s fun γ hγ => ?_
    rcases List.mem_append.1 hγ with hγ' | hγ'
    · rcases List.mem_append.1 hγ' with hγ'' | hγ''
      · exact h1 _ hγ''
      · exact h2 _ hγ''
    · exact h3 _ hγ'

/-! ### What a propagation establishes -/

/-- If the `propagator` did not drop the obligation, then afterwards the
obligation follows from its frame's context — whichever of the three
remaining branches was taken.  `true` is free, a subsumed obligation is
entailed by what was already there, and a propagated one is entailed because
it *is* there. -/
theorem handle_entails (O : Oracle L) (ll : Nat) (w : Work L S) (g : S.Frm)
    (φ : L.Form) (st : PropState L S)
    (hd : (handle L O ll w g φ st).dropped = st.dropped) :
    EntailedBy L (handle L O ll w g φ st).frames g φ := by
  rcases handle_cases O ll w g φ st with ⟨he, htop | hsub⟩ | ⟨he, _⟩ | ⟨he, _⟩
  · intro s _; rw [htop]; exact L.holds_top s
  · intro s hall
    refine isSubsumed_sound O _ _ _ φ hsub s ?_ ?_ ?_ <;> intro γ hγ
    · refine hall γ ((handle_grows O ll w g φ st) g γ ?_)
      rw [mem_ctx_iff]; exact Or.inl hγ
    · refine hall γ ((handle_grows O ll w g φ st) g γ ?_)
      rw [mem_ctx_iff]; exact Or.inr (Or.inl hγ)
    · refine hall γ ((handle_grows O ll w g φ st) g γ ?_)
      rw [mem_ctx_iff]; exact Or.inr (Or.inr hγ)
  · -- the dropping branch contradicts `hd`
    rw [he] at hd
    exact absurd hd (by simp)
  · -- the propagating branch: the conjuncts of `φ` are now obligations of `g`
    have hframes : (handle L O ll w g φ st).frames = addObligation L st.frames g φ := by
      rw [he]
    intro s hall
    rw [L.holds_conjuncts]
    intro ψ hψ
    refine hall ψ ?_
    rw [hframes]
    exact mem_ctx_of_mem_cand (mem_cand_addObligation_self st.frames g hψ)

/-- Everything the propagation of one work item derives is entailed by its
frame's context afterwards — provided nothing was dropped, which is exactly
the condition under which the engine carries on. -/
theorem propFold_entails (O : Oracle L) (ll : Nat) (w : Work L S) :
    ∀ (es : List (Edge L S.Frm)) (st : PropState L S),
      (propFold L O ll w es st).dropped = st.dropped →
      ∀ e ∈ es, ∀ (g : S.Frm) (φ : L.Form), edgeObligation L w e = some (g, φ) →
        EntailedBy L (propFold L O ll w es st).frames g φ := by
  intro es
  induction es with
  | nil => intro st _ e he; exact absurd he List.not_mem_nil
  | cons e rest ih =>
    intro st hdrop e' he' g φ hgφ
    rw [propFold] at hdrop ⊢
    cases heo : edgeObligation L w e with
    | none =>
      simp only [heo] at hdrop ⊢
      rcases List.mem_cons.1 he' with heq | hrest
      · rw [heq] at hgφ; rw [hgφ] at heo; simp at heo
      · exact ih st hdrop e' hrest g φ hgφ
    | some gφ =>
      obtain ⟨g1, φ1⟩ := gφ
      simp only [heo] at hdrop ⊢
      -- nothing was dropped by the tail, nor by this `handle`
      have hmid : (handle L O ll w g1 φ1 st).dropped = st.dropped := by
        obtain ⟨l1, h1⟩ := handle_dropped_append O ll w g1 φ1 st
        obtain ⟨l2, h2⟩ := propFold_dropped_append O ll w rest
          (handle L O ll w g1 φ1 st)
        rw [h2, h1, List.append_assoc] at hdrop
        have hsplit : l1 = [] ∧ l2 = [] := by
          have h3 := hdrop
          simp at h3
          exact h3
        rw [h1, hsplit.1, List.append_nil]
      have htail : (propFold L O ll w rest (handle L O ll w g1 φ1 st)).dropped
          = (handle L O ll w g1 φ1 st).dropped := by
        rw [hmid]; exact hdrop
      rcases List.mem_cons.1 he' with heq | hrest
      · -- the obligation of this very edge
        rw [heq] at hgφ
        have hpair := heo.symm.trans hgφ
        simp only [Option.some.injEq, Prod.mk.injEq] at hpair
        obtain ⟨hg1, hφ1⟩ := hpair
        subst hg1; subst hφ1
        exact (handle_entails O ll w g1 φ1 st hmid).mono
          (propFold_grows O ll w rest (handle L O ll w g1 φ1 st))
      · exact ih (handle L O ll w g1 φ1 st) htail e' hrest g φ hgφ

theorem propagateWork_entails (O : Oracle L) (ll : Nat) (w : Work L S)
    (st : PropState L S)
    (hdrop : (propagateWork L O ll w st).dropped = st.dropped) :
    ∀ e ∈ S.edges w.frame, ∀ (g : S.Frm) (φ : L.Form),
      edgeObligation L w e = some (g, φ) →
        EntailedBy L (propagateWork L O ll w st).frames g φ :=
  propFold_entails O ll w (S.edges w.frame) st hdrop

/-! ### The loop invariant -/

/-- Every formula a frame claims is either still in the queue — represented
by a work item that implies it — or already discharged. -/
def Inv (L : Lang) {S : Sys L} (st : LoopState L S) : Prop :=
  ∀ (f : S.Frm) (ψ : L.Form), ψ ∈ cand st.frames f →
    (∃ w ∈ st.queue, w.frame = f ∧ ∀ s, L.holds w.invariant s → L.holds ψ s) ∨
      Discharged L st.frames f ψ

/-- The seeded state satisfies the invariant: the obligations have just been
cleared, so a frame claims exactly its candidate invariants, and every one of
those is in the queue. -/
theorem Inv_seed (fs : Frames L S) :
    Inv L (⟨clearObligations fs, seedQueue (clearObligations fs)⟩ :
      LoopState L S) := by
  intro f ψ hψ
  refine Or.inl ⟨⟨f, ψ, [f]⟩, ?_, rfl, fun _ h => h⟩
  refine mem_seedQueue_of ?_
  rw [mem_cand_iff] at hψ
  rcases hψ with h | h
  · exact h
  · exact absurd h (by simp [clearObligations])

/-- The invariant survives an iteration that continues. -/
theorem Inv_oneStep (O : Oracle L) (ll : Nat) {st st' : LoopState L S}
    (hinv : Inv L st) (h : oneStep L O ll st = StepResult.more st') :
    Inv L st' := by
  -- unpack the iteration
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
        have hst' : st' = ⟨(propagateWork L O ll w ⟨st.frames, rest, []⟩).frames,
            (propagateWork L O ll w ⟨st.frames, rest, []⟩).queue⟩ := by
          injection h with h; exact h.symm
        -- the popped item is discharged, for everything it implies
        have hpop : ∀ ψ : L.Form, (∀ s, L.holds w.invariant s → L.holds ψ s) →
            Discharged L (propagateWork L O ll w ⟨st.frames, rest, []⟩).frames
              w.frame ψ := by
          intro ψ himp
          refine Discharged.weaken himp ⟨?_, ?_, ?_⟩
          · -- base case: every initial edge's query came back unsatisfiable
            intro init upd he s hs
            rw [counterexampleFound] at hc
            have := O.base_unsat init (L.inst upd w.invariant)
              (firstViolation_none hc init upd he) s hs
            rw [L.holds_inst] at this
            exact this
          · intro g upd he
            exact propagateWork_entails O ll w ⟨st.frames, rest, []⟩ hd
              _ he g _ (by rw [edgeObligation])
          · intro g c upd he
            exact propagateWork_entails O ll w ⟨st.frames, rest, []⟩ hd
              _ he g _ (by rw [edgeObligation])
        intro f ψ hψ
        rw [hst'] at hψ ⊢
        dsimp only at hψ ⊢
        rcases propagateWork_cand_mem O ll w ⟨st.frames, rest, []⟩ hψ
          with hold | ⟨φ, hconj, hqueue⟩
        · -- an old claim: it was queued or discharged before
          rcases hinv f ψ hold with ⟨w', hw', hwf, himp⟩ | hdis
          · rw [hq] at hw'
            rcases List.mem_cons.1 hw' with heq | hrest'
            · -- it was the item we just popped
              refine Or.inr ?_
              rw [← hwf, heq]
              exact hpop ψ (by rw [heq] at himp; exact himp)
            · -- still in the queue
              refine Or.inl ⟨w', ?_, hwf, himp⟩
              exact propagateWork_queue_sub O ll w ⟨st.frames, rest, []⟩ hrest'
          · exact Or.inr (hdis.mono
              (propagateWork_grows O ll w ⟨st.frames, rest, []⟩))
        · -- a new claim: `add_obligation` and the push happen together
          refine Or.inl ⟨⟨f, φ, w.path ++ [f]⟩, hqueue, rfl, fun s hs => ?_⟩
          rw [L.holds_conjuncts] at hs
          exact hs ψ hconj

theorem Inv_reaches (O : Oracle L) (ll : Nat) {st st' : LoopState L S}
    (hr : Reaches L O ll st st') (hinv : Inv L st) : Inv L st' := by
  induction hr with
  | refl st => exact hinv
  | more hstep _ ih => exact ih (Inv_oneStep O ll hinv hstep)

/-- A dry queue discharges every claim. -/
theorem Inv_done (O : Oracle L) (ll : Nat) {st : LoopState L S}
    {fs : Frames L S} (hinv : Inv L st)
    (h : oneStep L O ll st = StepResult.done fs) :
    ∀ (f : S.Frm) (ψ : L.Form), ψ ∈ cand fs f → Discharged L fs f ψ := by
  obtain ⟨hempty, hfs⟩ := oneStep_done O ll h
  subst hfs
  intro f ψ hψ
  rcases hinv f ψ hψ with ⟨w', hw', _⟩ | hdis
  · rw [hempty] at hw'; exact absurd hw' List.not_mem_nil
  · exact hdis

/-! ### An inductive invariant implies the property -/

/-- The semantic heart: if every claim of every frame is discharged, then
every claim holds in every reachable state of its frame.

The auxiliaries are *assumed*: they were proved in an earlier property's run,
and `hAux` is where that comes in.  An `other` edge is where `Recognised` is
needed — without it the model's `Reach` admits every state of the frame, and
the induction has no case to make.  Nothing is assumed about the initial
edges: the base-case query is asked about the state the constraint describes,
so `Discharged`'s first clause is already about `apply upd s`. -/
theorem reach_cand (hRec : Recognised S) {fs : Frames L S}
    (hAux : ∀ (g : S.Frm) a, a ∈ (fs g).auxiliaries →
      ∀ s, Reach S g s → L.holds a s)
    (hDis : ∀ (f : S.Frm) ψ, ψ ∈ cand fs f → Discharged L fs f ψ) :
    ∀ (f : S.Frm) (s : L.State), Reach S f s →
      ∀ ψ ∈ cand fs f, L.holds ψ s := by
  intro f s hreach
  induction hreach with
  | @initial f init upd s he hs =>
    intro ψ hψ
    exact (hDis f ψ hψ).1 init upd he s hs
  | @frame f g upd s he hg ih =>
    intro ψ hψ
    have hent := (hDis f ψ hψ).2.1 g upd he s ?_
    · rw [L.holds_inst] at hent; exact hent
    · intro γ hγ
      rw [mem_ctx_iff] at hγ
      rcases hγ with hγ | hγ | hγ
      · exact ih γ (by rw [mem_cand_iff]; exact Or.inl hγ)
      · exact ih γ (by rw [mem_cand_iff]; exact Or.inr hγ)
      · exact hAux g γ hγ s hg
  | @guarded f g c upd s he hg hc ih =>
    intro ψ hψ
    have hent := (hDis f ψ hψ).2.2 g c upd he s ?_
    · rw [L.holds_imp] at hent
      have := hent hc
      rw [L.holds_inst] at this
      exact this
    · intro γ hγ
      rw [mem_ctx_iff] at hγ
      rcases hγ with hγ | hγ | hγ
      · exact ih γ (by rw [mem_cand_iff]; exact Or.inl hγ)
      · exact ih γ (by rw [mem_cand_iff]; exact Or.inr hγ)
      · exact hAux g γ hγ s hg
  | @other f s he => exact absurd rfl (hRec f Edge.other he)

end ChcSolver
