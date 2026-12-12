/-
Module: The headline results

Puts `Proof/Closure.lean` (why `SUCCESS` is sound) and `Proof/Chain.lean`
(why `REFUTED` is sound) together through `inductiveness_check`, the
per-property effort loop and the property loop, and states the results for
`solver()` as a whole:

* `solveAll_sound` — every property the engine reports `SUCCESS` for holds on
  all reachable states, and every property it reports `REFUTED` for fails on
  some reachable state.  `DROPPED` claims nothing.
* `solveAll_no_unknown` — no property is left undecided, which is what makes
  `overall_outcome`'s `ALL_PASS` mean "all passed" (`Proof/Report.lean`).
* Both hold for an *arbitrary* generalization heuristic that neither forgets a
  candidate invariant nor invents an auxiliary fact (`GenSound`), which is
  the formal content of "the verdict does not depend on the heuristic".
-/

import ChcSolver.Proof.Chain
import ChcSolver.Impl.Solver

set_option autoImplicit false

namespace ChcSolver

attribute [local instance] Classical.propDecidable

variable {L : Lang} {S : Sys L}

/-! ### Auxiliary facts -/

/-- `framet::add_auxiliary` keeps the invariants. -/
theorem addAuxiliary_invariants (fs : Frames L S) (f g : S.Frm) (φ : L.Form) :
    ((addAuxiliary L fs f φ) g).invariants = (fs g).invariants := by
  by_cases hg : g = f
  · subst hg; rw [addAuxiliary, setFrame_same]
  · rw [addAuxiliary, setFrame_other hg]

theorem addAuxiliaries_invariants (props : List (Property L S)) :
    ∀ (fs : Frames L S) (f : S.Frm),
      ((addAuxiliaries L props fs) f).invariants = (fs f).invariants := by
  induction props with
  | nil => intro fs f; rw [addAuxiliaries]; rfl
  | cons p rest ih =>
    intro fs f
    rw [addAuxiliaries, List.foldl_cons]
    by_cases hp : p.status = Status.pass
    · simp only [hp, ite_true]
      rw [show (List.foldl _ (addAuxiliary L fs p.frame p.condition) rest) =
        addAuxiliaries L rest (addAuxiliary L fs p.frame p.condition) from rfl,
        ih, addAuxiliary_invariants]
    · simp only [hp, ite_false]
      rw [show (List.foldl _ fs rest) = addAuxiliaries L rest fs from rfl, ih]

/-- The auxiliaries a run starts with are sound, provided the properties that
contributed them really hold. -/
theorem addAuxiliaries_sound (props : List (Property L S))
    (hprops : ∀ p ∈ props, p.status = Status.pass →
      Holds S p.frame p.condition) :
    ∀ (fs : Frames L S),
      (∀ (f : S.Frm) a, a ∈ (fs f).auxiliaries →
        ∀ s, Reach S f s → L.holds a s) →
      ∀ (f : S.Frm) a, a ∈ ((addAuxiliaries L props fs) f).auxiliaries →
        ∀ s, Reach S f s → L.holds a s := by
  induction props with
  | nil => intro fs hfs f a ha; rw [addAuxiliaries] at ha; exact hfs f a ha
  | cons p rest ih =>
    intro fs hfs f a ha
    rw [addAuxiliaries, List.foldl_cons] at ha
    by_cases hp : p.status = Status.pass
    · simp only [hp, ite_true] at ha
      refine ih (fun q hq => hprops q (List.mem_cons_of_mem _ hq))
        (addAuxiliary L fs p.frame p.condition) ?_ f a ha
      intro g b hb s hreach
      by_cases hg : g = p.frame
      · subst hg
        rw [addAuxiliary, setFrame_same] at hb
        rcases List.mem_append.1 hb with hb' | hb'
        · exact hfs p.frame b hb' s hreach
        · have := hprops p (List.mem_cons_self ..) hp s hreach
          rw [L.holds_conjuncts] at this
          exact this b hb'
      · rw [addAuxiliary, setFrame_other hg] at hb
        exact hfs g b hb s hreach
    · simp only [hp, ite_false] at ha
      exact ih (fun q hq => hprops q (List.mem_cons_of_mem _ hq)) fs hfs f a ha

/-! ### One `inductiveness_check` -/

/-- The queue loop only adds obligations, whatever it returns. -/
theorem run_obligOnly (O : Oracle L) (ll : Nat) (st : LoopState L S)
    {r : InductivenessResult L S} {fs' : Frames L S}
    (h : run L O ll st = (r, fs')) : ObligOnly st.frames fs' := by
  obtain ⟨stf, hreach, hcase⟩ := run_spec O ll st
  have hmid : ObligOnly st.frames stf.frames := reaches_obligOnly O ll hreach
  rcases hcase with ⟨fs, hstep, hrun⟩ | ⟨w, s, fs, hstep, hrun⟩ |
    ⟨w, fs, hstep, hrun⟩
  · rw [h] at hrun
    injection hrun with _ hfs
    obtain ⟨_, hfs'⟩ := oneStep_done O ll hstep
    have heq : fs' = stf.frames := hfs.trans hfs'
    rw [heq]
    exact hmid
  · rw [h] at hrun
    injection hrun with _ hfs
    obtain ⟨_, hfs', _⟩ := oneStep_baseFail O ll hstep
    have heq : fs' = stf.frames := hfs.trans hfs'
    rw [heq]
    exact hmid
  · rw [h] at hrun
    injection hrun with _ hfs
    obtain ⟨w', rest, _, hoo, _⟩ := oneStep_stepFail O ll hstep
    rw [hfs]
    exact ObligOnly.trans hmid hoo

theorem inductivenessCheck_frames (O : Oracle L) (ll : Nat)
    (props : List (Property L S)) (fs : Frames L S)
    {r : InductivenessResult L S} {fs' : Frames L S}
    (h : inductivenessCheck L O ll props fs = (r, fs')) :
    (∀ f : S.Frm, (fs' f).invariants = (fs f).invariants) ∧
      (∀ f : S.Frm, (fs' f).auxiliaries =
        ((addAuxiliaries L props fs) f).auxiliaries) := by
  rw [inductivenessCheck] at h
  have hoo := run_obligOnly O ll _ h
  refine ⟨fun f => ?_, fun f => ?_⟩
  · obtain ⟨hi, _, _⟩ := hoo f
    rw [hi]
    show ((clearObligations (addAuxiliaries L props fs)) f).invariants = _
    rw [clearObligations]
    exact addAuxiliaries_invariants props fs f
  · obtain ⟨_, ha, _⟩ := hoo f
    rw [ha]
    show ((clearObligations (addAuxiliaries L props fs)) f).auxiliaries = _
    rw [clearObligations]

/-- `INDUCTIVE` means every candidate invariant the check started from holds
on every reachable state of its frame. -/
theorem inductivenessCheck_saturated_sound (hRec : Recognised S)
    (hInit : InitialPlain S) (O : Oracle L) (ll : Nat)
    (props : List (Property L S)) (fs : Frames L S) {fs' : Frames L S}
    (hprops : ∀ p ∈ props, p.status = Status.pass →
      Holds S p.frame p.condition)
    (hfsaux : ∀ (f : S.Frm) a, a ∈ (fs f).auxiliaries →
      ∀ s, Reach S f s → L.holds a s)
    (h : inductivenessCheck L O ll props fs =
      (InductivenessResult.saturated, fs')) :
    ∀ (f : S.Frm) ψ, ψ ∈ (fs f).invariants → Holds S f ψ := by
  -- the state the loop started from
  have hrun : run L O ll ⟨clearObligations (addAuxiliaries L props fs),
      seedQueue (clearObligations (addAuxiliaries L props fs))⟩ =
      (InductivenessResult.saturated, fs') := by
    rw [inductivenessCheck] at h; exact h
  -- the loop invariant holds at the end
  obtain ⟨stf, hreach, hcase⟩ := run_spec O ll
    (⟨clearObligations (addAuxiliaries L props fs),
      seedQueue (clearObligations (addAuxiliaries L props fs))⟩ : LoopState L S)
  have hinvf : Inv L stf :=
    Inv_reaches O ll hreach (Inv_seed (addAuxiliaries L props fs))
  rcases hcase with ⟨fsd, hstep, hres⟩ | ⟨w, s, fsd, hstep, hres⟩ |
    ⟨w, fsd, hstep, hres⟩
  · -- saturated: every claim of the final frames is discharged
    rw [hrun] at hres
    injection hres with _ hfs
    have hdis : ∀ (f : S.Frm) ψ, ψ ∈ cand fsd f → Discharged L fsd f ψ :=
      Inv_done O ll hinvf hstep
    have hfsd : fsd = fs' := hfs.symm
    rw [hfsd] at hdis
    -- the auxiliaries of the final frames are sound
    obtain ⟨hinv', haux'⟩ := inductivenessCheck_frames O ll props fs h
    have hauxsound : ∀ (g : S.Frm) a, a ∈ (fs' g).auxiliaries →
        ∀ s, Reach S g s → L.holds a s := by
      intro g a ha s hreach'
      rw [haux' g] at ha
      exact addAuxiliaries_sound props hprops fs hfsaux g a ha s hreach'
    intro f ψ hψ s hreach'
    refine reach_cand hRec hInit hauxsound hdis f s hreach' ψ ?_
    rw [mem_cand_iff, hinv' f]
    exact Or.inl hψ
  · rw [hrun] at hres; injection hres with hr _; exact absurd hr (by simp)
  · rw [hrun] at hres; injection hres with hr _; exact absurd hr (by simp)

/-- `BASE_CASE_FAIL` on a check whose candidate invariants are all conjuncts
of the property is a counterexample. -/
theorem inductivenessCheck_baseCaseFail_fails (hInit : InitialPlain S)
    (O : Oracle L) (ll : Nat) (props : List (Property L S))
    (fs : Frames L S) {fs' : Frames L S} {P : L.Form} {Fp : S.Frm}
    {w : Work L S} {s : L.State}
    (hinv0 : ∀ (f : S.Frm) c, c ∈ (fs f).invariants →
      f = Fp ∧ ∀ s, L.holds P s → L.holds c s)
    (h : inductivenessCheck L O ll props fs =
      (InductivenessResult.baseCaseFail w s, fs')) :
    Fails S Fp P := by
  have hrun : run L O ll ⟨clearObligations (addAuxiliaries L props fs),
      seedQueue (clearObligations (addAuxiliaries L props fs))⟩ =
      (InductivenessResult.baseCaseFail w s, fs') := by
    rw [inductivenessCheck] at h; exact h
  obtain ⟨stf, hreach, hcase⟩ := run_spec O ll
    (⟨clearObligations (addAuxiliaries L props fs),
      seedQueue (clearObligations (addAuxiliaries L props fs))⟩ : LoopState L S)
  have hseed : AllChained L S P Fp
      (⟨clearObligations (addAuxiliaries L props fs),
        seedQueue (clearObligations (addAuxiliaries L props fs))⟩ :
        LoopState L S) := by
    refine AllChained_seed ?_
    intro f c hc
    refine hinv0 f c ?_
    rw [← addAuxiliaries_invariants props fs f]
    exact hc
  have hallf : AllChained L S P Fp stf := AllChained_reaches O ll hreach hseed
  rcases hcase with ⟨fsd, hstep, hres⟩ | ⟨w', s', fsd, hstep, hres⟩ |
    ⟨w', fsd, hstep, hres⟩
  · rw [hrun] at hres; injection hres with hr _; exact absurd hr (by simp)
  · rw [hrun] at hres
    injection hres with hr _
    injection hr with hw hs
    subst hw; subst hs
    exact baseFail_fails hInit O ll hallf hstep
  · rw [hrun] at hres; injection hres with hr _; exact absurd hr (by simp)

/-! ### The effort loop -/

/-- What soundness needs from the generalization heuristic, and all it needs:
it may add candidate invariants, but it must not drop one, and it must not
introduce an auxiliary fact out of thin air. -/
def GenSound (gen : Frames L S → Work L S → Option (Frames L S)) : Prop :=
  ∀ (fs : Frames L S) (w : Work L S) (fs' : Frames L S), gen fs w = some fs' →
    (∀ (f : S.Frm) φ, φ ∈ (fs f).invariants → φ ∈ (fs' f).invariants) ∧
    (∀ (f : S.Frm) a, a ∈ (fs' f).auxiliaries → a ∈ (fs f).auxiliaries)

/-- `REFUTED` can only come out of the first iteration, because that is the
only one where `iteration == 0`. -/
theorem solveLoop_refuted_iteration_zero (O : Oracle L) (ll : Nat)
    (gen : Frames L S → Work L S → Option (Frames L S)) (props : List (Property L S)) :
    ∀ (fuel iteration : Nat) (fs : Frames L S) {w : Work L S} {s : L.State}
      {fs' : Frames L S},
      solveLoop L O ll gen props fuel iteration fs = (Verdict.refuted w s, fs') →
      iteration = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro iteration fs w s fs' h
    rw [solveLoop] at h
    injection h with hv _
    exact absurd hv (by simp)
  | succ fuel ih =>
    intro iteration fs w s fs' h
    rw [solveLoop] at h
    cases hic : inductivenessCheck L O ll props fs with
    | mk r fs1 =>
      simp only [hic] at h
      cases r with
      | saturated => injection h with hv _; exact absurd hv (by simp)
      | baseCaseFail w' s' =>
        by_cases hz : iteration = 0
        · exact hz
        · simp only [hz, ite_false] at h
          injection h with hv _
          exact absurd hv (by simp)
      | stepCaseFail w' =>
        cases hg : gen fs1 w' with
        | none => simp only [hg] at h; injection h with hv _; exact absurd hv (by simp)
        | some fs2 =>
          simp only [hg] at h
          exact absurd (ih (iteration + 1) fs2 h) (by simp)

/-- `PASS` from the effort loop means every candidate invariant the loop
started with holds. -/
theorem solveLoop_pass_sound (hRec : Recognised S) (hInit : InitialPlain S)
    (O : Oracle L) (ll : Nat) (gen : Frames L S → Work L S → Option (Frames L S))
    (hgen : GenSound gen) (props : List (Property L S))
    (hprops : ∀ p ∈ props, p.status = Status.pass →
      Holds S p.frame p.condition) :
    ∀ (fuel iteration : Nat) (fs : Frames L S) {fs' : Frames L S},
      (∀ (f : S.Frm) a, a ∈ (fs f).auxiliaries →
        ∀ s, Reach S f s → L.holds a s) →
      solveLoop L O ll gen props fuel iteration fs = (Verdict.pass, fs') →
      ∀ (f : S.Frm) ψ, ψ ∈ (fs f).invariants → Holds S f ψ := by
  intro fuel
  induction fuel with
  | zero =>
    intro iteration fs fs' _ h
    rw [solveLoop] at h
    injection h with hv _
    exact absurd hv (by simp)
  | succ fuel ih =>
    intro iteration fs fs' hfsaux h
    rw [solveLoop] at h
    cases hic : inductivenessCheck L O ll props fs with
    | mk r fs1 =>
      simp only [hic] at h
      cases r with
      | saturated =>
        injection h with _ hfs
        exact inductivenessCheck_saturated_sound hRec hInit O ll props fs
          hprops hfsaux (by rw [hic, hfs])
      | baseCaseFail w' s' =>
        by_cases hz : iteration = 0
        · simp only [hz, ite_true] at h
          injection h with hv _
          exact absurd hv (by simp)
        · simp only [hz, ite_false] at h
          injection h with hv _
          exact absurd hv (by simp)
      | stepCaseFail w' =>
        -- the next iteration starts from the generalized frames
        obtain ⟨hinv1, haux1⟩ := inductivenessCheck_frames O ll props fs
          (by rw [hic])
        cases hg : gen fs1 w' with
        | none =>
          simp only [hg] at h
          injection h with hv _
          exact absurd hv (by simp)
        | some fs2 =>
          simp only [hg] at h
          obtain ⟨hginv, hgaux⟩ := hgen fs1 w' fs2 hg
          intro f ψ hψ
          refine ih (iteration + 1) fs2 ?_ h f ψ ?_
          · intro g a ha s hreach
            have ha1 : a ∈ (fs1 g).auxiliaries := hgaux g a ha
            rw [haux1 g] at ha1
            exact addAuxiliaries_sound props hprops fs hfsaux g a ha1 s hreach
          · refine hginv f ψ ?_
            rw [hinv1 f]
            exact hψ

/-- `REFUTED` from the effort loop is a genuine counterexample. -/
theorem solveLoop_refuted_sound (hInit : InitialPlain S) (O : Oracle L)
    (ll : Nat) (gen : Frames L S → Work L S → Option (Frames L S))
    (props : List (Property L S)) {P : L.Form} {Fp : S.Frm} :
    ∀ (fuel : Nat) (fs : Frames L S) {w : Work L S} {s : L.State}
      {fs' : Frames L S},
      (∀ (f : S.Frm) c, c ∈ (fs f).invariants →
        f = Fp ∧ ∀ s, L.holds P s → L.holds c s) →
      solveLoop L O ll gen props fuel 0 fs = (Verdict.refuted w s, fs') →
      Fails S Fp P := by
  intro fuel
  cases fuel with
  | zero =>
    intro fs w s fs' _ h
    rw [solveLoop] at h
    injection h with hv _
    exact absurd hv (by simp)
  | succ fuel =>
    intro fs w s fs' hinv0 h
    rw [solveLoop] at h
    cases hic : inductivenessCheck L O ll props fs with
    | mk r fs1 =>
      simp only [hic] at h
      cases r with
      | saturated => injection h with hv _; exact absurd hv (by simp)
      | baseCaseFail w' s' =>
        simp only [ite_true] at h
        injection h with hv _
        injection hv with hw hs
        subst hw; subst hs
        exact inductivenessCheck_baseCaseFail_fails hInit O ll props fs hinv0
          (by rw [hic])
      | stepCaseFail w' =>
        cases hg : gen fs1 w' with
        | none => simp only [hg] at h; injection h with hv _; exact absurd hv (by simp)
        | some fs2 =>
          simp only [hg] at h
          exact absurd (solveLoop_refuted_iteration_zero O ll gen props fuel 1
            fs2 h) (by simp)

/-! ### One property -/

theorem resetAll_invariants (fs : Frames L S) (f : S.Frm) :
    ((resetAll fs) f).invariants = [] := rfl

theorem resetAll_auxiliaries (fs : Frames L S) (f : S.Frm) :
    ((resetAll fs) f).auxiliaries = [] := rfl

theorem addInvariant_invariants_self (fs : Frames L S) (f : S.Frm)
    (φ : L.Form) :
    ((addInvariant L fs f φ) f).invariants = (fs f).invariants ++ L.conjuncts φ := by
  rw [addInvariant, setFrame_same]

theorem addInvariant_invariants_other (fs : Frames L S) {f g : S.Frm}
    (h : g ≠ f) (φ : L.Form) :
    ((addInvariant L fs f φ) g).invariants = (fs g).invariants := by
  rw [addInvariant, setFrame_other h]

theorem addInvariant_auxiliaries (fs : Frames L S) (f g : S.Frm) (φ : L.Form) :
    ((addInvariant L fs f φ) g).auxiliaries = (fs g).auxiliaries := by
  by_cases hg : g = f
  · subst hg; rw [addInvariant, setFrame_same]
  · rw [addInvariant, setFrame_other hg]

/-- `solver()` changes a property's status and trace, nothing else. -/
theorem solveProperty_preserves (O : Oracle L) (ll el : Nat)
    (gen : Frames L S → Work L S → Option (Frames L S)) (props : List (Property L S))
    (p : Property L S) (fs : Frames L S) :
    (solveProperty L O ll el gen props p fs).1.frame = p.frame ∧
      (solveProperty L O ll el gen props p fs).1.condition = p.condition := by
  rw [solveProperty]
  cases hsl : solveLoop L O ll gen props el 0
      (addInvariant L (resetAll fs) p.frame p.condition) with
  | mk v fs' => cases v <;> exact ⟨rfl, rfl⟩

/-- The verdict for one property is sound, in both directions that claim
anything. -/
theorem solveProperty_sound (hRec : Recognised S) (hInit : InitialPlain S)
    (O : Oracle L) (ll el : Nat) (gen : Frames L S → Work L S → Option (Frames L S))
    (hgen : GenSound gen) (props : List (Property L S))
    (hprops : ∀ p ∈ props, p.status = Status.pass →
      Holds S p.frame p.condition)
    (p : Property L S) (fs : Frames L S) :
    ((solveProperty L O ll el gen props p fs).1.status = Status.pass →
        Holds S p.frame p.condition) ∧
      ((solveProperty L O ll el gen props p fs).1.status = Status.refuted →
        Fails S p.frame p.condition) := by
  -- the frames the loop starts from: `I = P` at the property's frame
  have hinvs : ∀ (f : S.Frm) c,
      c ∈ ((addInvariant L (resetAll fs) p.frame p.condition) f).invariants →
      f = p.frame ∧ c ∈ L.conjuncts p.condition := by
    intro f c hc
    by_cases hf : f = p.frame
    · subst hf
      rw [addInvariant_invariants_self, resetAll_invariants,
        List.nil_append] at hc
      exact ⟨rfl, hc⟩
    · rw [addInvariant_invariants_other (resetAll fs) hf p.condition,
        resetAll_invariants] at hc
      exact absurd hc List.not_mem_nil
  have hauxs : ∀ (f : S.Frm) a,
      a ∈ ((addInvariant L (resetAll fs) p.frame p.condition) f).auxiliaries →
      ∀ s, Reach S f s → L.holds a s := by
    intro f a ha
    rw [addInvariant_auxiliaries, resetAll_auxiliaries] at ha
    exact absurd ha List.not_mem_nil
  rw [solveProperty]
  cases hsl : solveLoop L O ll gen props el 0
      (addInvariant L (resetAll fs) p.frame p.condition) with
  | mk v fs' =>
    cases v with
    | pass =>
      refine ⟨fun _ s hreach => ?_, fun hst => ?_⟩
      · rw [L.holds_conjuncts]
        intro ψ hψ
        refine solveLoop_pass_sound hRec hInit O ll gen hgen props hprops el 0
          (addInvariant L (resetAll fs) p.frame p.condition) hauxs hsl
          p.frame ψ ?_ s hreach
        rw [addInvariant_invariants_self, resetAll_invariants,
          List.nil_append]
        exact hψ
      · exact absurd hst (by simp)
    | refuted w s =>
      refine ⟨fun hst => ?_, fun _ => ?_⟩
      · exact absurd hst (by simp)
      · refine solveLoop_refuted_sound hInit O ll gen props el
          (addInvariant L (resetAll fs) p.frame p.condition) ?_ hsl
        intro f c hc
        obtain ⟨hf, hconj⟩ := hinvs f c hc
        refine ⟨hf, fun s hP => ?_⟩
        rw [L.holds_conjuncts] at hP
        exact hP c hconj
    | dropped =>
      refine ⟨fun hst => ?_, fun hst => ?_⟩
      · exact absurd hst (by simp)
      · exact absurd hst (by simp)

theorem solveProperty_status (O : Oracle L) (ll el : Nat)
    (gen : Frames L S → Work L S → Option (Frames L S)) (props : List (Property L S))
    (p : Property L S) (fs : Frames L S) :
    (solveProperty L O ll el gen props p fs).1.status ≠ Status.unknown := by
  rw [solveProperty]
  cases hsl : solveLoop L O ll gen props el 0
      (addInvariant L (resetAll fs) p.frame p.condition) with
  | mk v fs' => cases v <;> simp

/-! ### All properties -/

/-- The result of `solver()`: every verdict it reports is correct. -/
theorem solveAll_sound (hRec : Recognised S) (hInit : InitialPlain S)
    (O : Oracle L) (ll el : Nat) (gen : Frames L S → Work L S → Option (Frames L S))
    (hgen : GenSound gen) :
    ∀ (todo done : List (Property L S)) (fs : Frames L S),
      (∀ p ∈ done, p.status = Status.pass → Holds S p.frame p.condition) →
      (∀ p ∈ done, p.status = Status.refuted → Fails S p.frame p.condition) →
      ∀ p ∈ solveAll L O ll el gen done todo fs,
        (p.status = Status.pass → Holds S p.frame p.condition) ∧
          (p.status = Status.refuted → Fails S p.frame p.condition) := by
  intro todo
  induction todo with
  | nil =>
    intro done fs hpass hrefuted p hp
    rw [solveAll] at hp
    exact ⟨hpass p hp, hrefuted p hp⟩
  | cons q rest ih =>
    intro done fs hpass hrefuted p hp
    rw [solveAll] at hp
    cases hsp : solveProperty L O ll el gen done q fs with
    | mk q' fs' =>
      simp only [hsp] at hp
      have hq' := solveProperty_sound hRec hInit O ll el gen hgen done hpass q fs
      have hpres := solveProperty_preserves O ll el gen done q fs
      rw [hsp] at hq' hpres
      have hframe : q'.frame = q.frame := hpres.1
      have hcond : q'.condition = q.condition := hpres.2
      refine ih (done ++ [q']) fs' ?_ ?_ p hp
      · intro r hr
        rcases List.mem_append.1 hr with hr' | hr'
        · exact hpass r hr'
        · rcases List.mem_cons.1 hr' with heq | hnil
          · rw [heq]
            intro hst
            rw [hframe, hcond]
            exact hq'.1 hst
          · exact absurd hnil List.not_mem_nil
      · intro r hr
        rcases List.mem_append.1 hr with hr' | hr'
        · exact hrefuted r hr'
        · rcases List.mem_cons.1 hr' with heq | hnil
          · rw [heq]
            intro hst
            rw [hframe, hcond]
            exact hq'.2 hst
          · exact absurd hnil List.not_mem_nil

/-- No property is left undecided. -/
theorem solveAll_no_unknown (O : Oracle L) (ll el : Nat)
    (gen : Frames L S → Work L S → Option (Frames L S)) :
    ∀ (todo done : List (Property L S)) (fs : Frames L S),
      (∀ p ∈ done, p.status ≠ Status.unknown) →
      ∀ p ∈ solveAll L O ll el gen done todo fs, p.status ≠ Status.unknown := by
  intro todo
  induction todo with
  | nil => intro done fs hdone p hp; rw [solveAll] at hp; exact hdone p hp
  | cons q rest ih =>
    intro done fs hdone p hp
    rw [solveAll] at hp
    cases hsp : solveProperty L O ll el gen done q fs with
    | mk q' fs' =>
      simp only [hsp] at hp
      have hq' := solveProperty_status O ll el gen done q fs
      rw [hsp] at hq'
      refine ih (done ++ [q']) fs' ?_ p hp
      intro r hr
      rcases List.mem_append.1 hr with hr' | hr'
      · exact hdone r hr'
      · rcases List.mem_cons.1 hr' with heq | hnil
        · rw [heq]; exact hq'
        · exact absurd hnil List.not_mem_nil

end ChcSolver
