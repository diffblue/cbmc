/-
Module: Why `REFUTED` means the property fails

The engine reports `REFUTED` when the base-case query succeeds on iteration 0
(`solver.cpp:91-97`):

    case inductiveness_resultt::BASE_CASE_FAIL:
      if(iteration == 0)
      {
        // no generalization done, so this is a counterexample
        property.status = propertyt::REFUTED;
        return; // DONE
      }

The comment is the whole argument, and this module is that argument made
precise.  On iteration 0 every obligation in the queue is a *backward chain*
from the property: an obligation `φ` at frame `g` with path `p` satisfies "if
`φ` fails in a state `s` of `g`, then following the `|p| - 1` edges recorded
in `p` from `s` leads to a state of the property's frame where the property
fails".  `Chained` is that statement, and it is preserved by every
propagation, because a propagation replaces `φ` by its pre-image along one
edge and appends that edge's source frame to the path.

Two things make this verdict cheaper to justify than `SUCCESS`:

* it needs no `Recognised` hypothesis — a constraint the engine ignores
  cannot invent a counterexample, it can only hide one;
* it uses the *other* direction of `Lang.holds_inst`, and the `sat` rather
  than the `unsat` answer of the oracle.

What it does still need is `InitialPlain` (`counterexample_found` asks about
the initial state without applying the right-hand side's update) and the
oracle's `base_sat`, i.e. that a satisfying assignment of
`initial_state(ς) ∧ ¬φ` really is one.  The engine does not replay the
counterexample it prints, so nothing in the implementation checks that.
-/

import ChcSolver.Proof.Closure

set_option autoImplicit false

namespace ChcSolver

attribute [local instance] Classical.propDecidable

variable {L : Lang} {S : Sys L}

/-- `¬(a → b) → a ∧ ¬b`, which Lean core does not have under that name. -/
theorem not_imp_split {a b : Prop} (h : ¬(a → b)) : a ∧ ¬b := by
  refine ⟨?_, fun hb => h fun _ => hb⟩
  exact Classical.byContradiction fun ha => h fun ha' => absurd ha' ha

/-- The work item `w` is a backward chain from the property `P` at frame
`Fp`: a state of `w.frame` violating `w.invariant` leads, along the edges
`w.path` records, to a state of `Fp` violating `P`. -/
def Chained (L : Lang) (S : Sys L) (P : L.Form) (Fp : S.Frm)
    (w : Work L S) : Prop :=
  w.path ≠ [] ∧
  ∀ s, ¬ L.holds w.invariant s →
    ∃ t, Steps S (w.path.length - 1) w.frame s Fp t ∧ ¬ L.holds P t

/-- A seeded obligation is a chain of length zero. -/
theorem Chained.seed {P c : L.Form} {Fp : S.Frm}
    (himp : ∀ s, L.holds P s → L.holds c s) :
    Chained L S P Fp (⟨Fp, c, [Fp]⟩ : Work L S) := by
  refine ⟨by simp, fun s hs => ⟨s, ?_, fun hP => hs (himp s hP)⟩⟩
  simpa using Steps.refl

/-- Propagating a chain across one edge extends it by one step. -/
theorem Chained.push {P : L.Form} {Fp : S.Frm} {w : Work L S}
    {e : Edge L S.Frm} {g : S.Frm} {φ : L.Form}
    (hw : Chained L S P Fp w) (he : e ∈ S.edges w.frame)
    (heo : edgeObligation L w e = some (g, φ)) :
    Chained L S P Fp (⟨g, φ, w.path ++ [g]⟩ : Work L S) := by
  obtain ⟨hne, hchain⟩ := hw
  have hlen : (w.path ++ [g]).length - 1 = (w.path.length - 1) + 1 := by
    have : w.path.length ≠ 0 := fun h => hne (List.eq_nil_of_length_eq_zero h)
    simp only [List.length_append, List.length_singleton]
    omega
  refine ⟨by simp, fun s hs => ?_⟩
  rw [hlen]
  -- which edge shape produced this obligation?
  match e with
  | Edge.frame g' upd =>
    rw [edgeObligation] at heo
    simp only [Option.some.injEq, Prod.mk.injEq] at heo
    obtain ⟨hg, hφ⟩ := heo
    subst hg; subst hφ
    rw [L.holds_inst] at hs
    obtain ⟨t, hst, hP⟩ := hchain (L.apply upd s) hs
    exact ⟨t, Steps.frame he hst, hP⟩
  | Edge.guarded g' c upd =>
    rw [edgeObligation] at heo
    simp only [Option.some.injEq, Prod.mk.injEq] at heo
    obtain ⟨hg, hφ⟩ := heo
    subst hg; subst hφ
    rw [L.holds_imp] at hs
    obtain ⟨hc, hns⟩ := not_imp_split hs
    rw [L.holds_inst] at hns
    obtain ⟨t, hst, hP⟩ := hchain (L.apply upd s) hns
    exact ⟨t, Steps.guarded he hc hst, hP⟩
  | Edge.initial init upd => rw [edgeObligation] at heo; simp at heo
  | Edge.other => rw [edgeObligation] at heo; simp at heo

/-- The invariant: every obligation in the queue is a chain. -/
def AllChained (L : Lang) (S : Sys L) (P : L.Form) (Fp : S.Frm)
    (st : LoopState L S) : Prop :=
  ∀ w ∈ st.queue, Chained L S P Fp w

/-- At iteration 0 the only candidate invariants are the conjuncts of the
property, so the seeded queue consists of chains. -/
theorem AllChained_seed {P : L.Form} {Fp : S.Frm} {fs : Frames L S}
    (hinv : ∀ (f : S.Frm) c, c ∈ (fs f).invariants →
      f = Fp ∧ ∀ s, L.holds P s → L.holds c s) :
    AllChained L S P Fp ⟨fs, seedQueue fs⟩ := by
  intro w hw
  obtain ⟨hmem, hpath⟩ := mem_seedQueue hw
  obtain ⟨hf, himp⟩ := hinv w.frame w.invariant hmem
  have : w = ⟨Fp, w.invariant, [Fp]⟩ := by
    obtain ⟨f, φ, p⟩ := w
    simp only at hf hpath
    subst hf
    simp_all
  rw [this]
  exact Chained.seed himp

theorem AllChained_oneStep (O : Oracle L) (ll : Nat) {P : L.Form} {Fp : S.Frm}
    {st st' : LoopState L S} (hall : AllChained L S P Fp st)
    (h : oneStep L O ll st = StepResult.more st') :
    AllChained L S P Fp st' := by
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
        have hqueue : st'.queue =
            (propagateWork L O ll w ⟨st.frames, rest, []⟩).queue := by
          injection h with h; rw [← h]
        have hwchain : Chained L S P Fp w := by
          refine hall w ?_
          rw [hq]
          exact List.mem_cons_self ..
        intro x hx
        rw [hqueue] at hx
        rcases propagateWork_queue_mem O ll w ⟨st.frames, rest, []⟩ hx
          with hold | ⟨e, he, g, φ, heo, hxeq⟩
        · refine hall x ?_
          rw [hq]
          exact List.mem_cons_of_mem _ hold
        · rw [hxeq]
          exact hwchain.push he heo

theorem AllChained_reaches (O : Oracle L) (ll : Nat) {P : L.Form} {Fp : S.Frm}
    {st st' : LoopState L S} (hr : Reaches L O ll st st')
    (hall : AllChained L S P Fp st) : AllChained L S P Fp st' := by
  induction hr with
  | refl st => exact hall
  | more hstep _ ih => exact ih (AllChained_oneStep O ll hall hstep)

/-- A base-case failure on a chain is a counterexample: an initial state, a
run of `|path| - 1` edges, and a state of the property's frame where the
property fails. -/
theorem baseFail_counterexample (O : Oracle L) (ll : Nat) {P : L.Form}
    {Fp : S.Frm} {st : LoopState L S} {w : Work L S} {s : L.State}
    {fs : Frames L S} (hall : AllChained L S P Fp st)
    (h : oneStep L O ll st = StepResult.baseFail w s fs) :
    (∃ init upd, Edge.initial init upd ∈ S.edges w.frame ∧ init s) ∧
      ∃ t, Steps S (w.path.length - 1) w.frame s Fp t ∧ ¬ L.holds P t := by
  obtain ⟨⟨rest, hq⟩, _, hcef⟩ := oneStep_baseFail O ll h
  have hchain : Chained L S P Fp w := by
    refine hall w ?_
    rw [hq]
    exact List.mem_cons_self ..
  rw [counterexampleFound] at hcef
  obtain ⟨init, upd, hmem, hbase⟩ := firstViolation_some hcef
  obtain ⟨hinit, hviol⟩ := O.base_sat init w.invariant s hbase
  exact ⟨⟨init, upd, hmem, hinit⟩, hchain.2 s hviol⟩

/-- …and that counterexample is a reachable violating state. -/
theorem baseFail_fails (hInit : InitialPlain S) (O : Oracle L) (ll : Nat)
    {P : L.Form} {Fp : S.Frm} {st : LoopState L S} {w : Work L S}
    {s : L.State} {fs : Frames L S} (hall : AllChained L S P Fp st)
    (h : oneStep L O ll st = StepResult.baseFail w s fs) :
    Fails S Fp P := by
  obtain ⟨⟨init, upd, hmem, hinit⟩, t, hsteps, hP⟩ :=
    baseFail_counterexample O ll hall h
  refine ⟨t, ?_, hP⟩
  refine reach_of_steps S hsteps ?_
  have := Reach.initial (S := S) hmem hinit
  rw [hInit w.frame init upd hmem s] at this
  exact this

end ChcSolver
