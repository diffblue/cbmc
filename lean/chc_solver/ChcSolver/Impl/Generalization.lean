/-
Module: Generalization by dropping disjuncts

Models `src/cprover/generalization.cpp`.

    class frequency_mapt
    {
      explicit frequency_mapt(const exprt &expr) { setup_rec(expr); }
      void operator()(const exprt &expr) { count_rec(expr); }
      using counterst = std::map<exprt, std::size_t>;
      std::vector<counterst::const_iterator> frequencies() const
      {
        ... std::sort(result.begin(), result.end(),
              [](a, b) -> bool { return a->second > b->second; });
        return result;
      }
      void count_rec(const exprt &expr)
      {
        if(expr.id() == ID_or) { for(auto &op : expr.operands()) count_rec(op); }
        else { auto it = counters.find(expr); if(it != counters.end()) it->second++; }
      }
      void setup_rec(const exprt &expr)
      {
        if(expr.id() == ID_or) { for(auto &op : expr.operands()) setup_rec(op); }
        else counters.emplace(expr, 0);
      }
    };

    bool generalization(frames, dropped, property, solver_options)
    {
      auto &frame = frames[dropped.frame.index];
      frequency_mapt frequency_map(dropped.invariant);
      for(auto &i : frame.invariants) frequency_map(i);
      for(auto &o : frame.obligations) frequency_map(o);
      const auto frequencies = frequency_map.frequencies();
      if(frequencies.empty())
        return false;
      exprt::operandst disjuncts;
      for(auto entry : frequencies)
        if(entry->second == frequencies.front()->second)
          disjuncts.push_back(entry->first);
      // Does this actually strengthen the formula?
      if(disjuncts.size() < frequencies.size())
      {
        auto new_invariant = disjunction(disjuncts);
        frame.add_invariant(new_invariant);
        return true;
      }
      else
      {
        // no, give up
        return false;
      }
    }

Modelling notes.

* The `std::sort` by descending frequency, then taking the prefix equal to
  `frequencies.front()->second`, selects exactly the keys of maximal
  frequency.  The model selects them directly, so the sort — which is not a
  strict weak ordering issue here, the comparator is on `std::size_t` — does
  not appear.  The *order* of the disjuncts in the new invariant does depend
  on the sort; nothing downstream does.
* The `frequencies.empty()` test is what makes `frequencies.front()` below it
  defined.  In the model it is redundant — with no keys nothing can be
  selected, so the length test fails anyway — and it is modelled all the same,
  because in the C++ it is the difference between a `return false` and
  dereferencing `begin()` of an empty vector.
* The `bool` result says whether a new candidate invariant was added, and is
  `none` here: `solveLoop` stops when the generalization cannot strengthen,
  because the inductiveness check is a function of the frames and would
  repeat its outcome.
* No theorem in `Proof/` constrains this function: `solveLoop` takes the
  generalization as a parameter, and the soundness results hold for *any*
  function of this type.  That is the formal content of "the verdict does not
  depend on the heuristic".
-/

import ChcSolver.Impl.Inductiveness

set_option autoImplicit false

namespace ChcSolver

attribute [local instance] Classical.propDecidable

variable {L : Lang} {S : Sys L}

/-- Duplicate removal, as `std::map` does it for the counter keys. -/
noncomputable def dedup : List L.Form → List L.Form
  | [] => []
  | a :: l => if a ∈ dedup l then dedup l else a :: dedup l

theorem mem_dedup {l : List L.Form} {a : L.Form} (h : a ∈ dedup l) : a ∈ l := by
  induction l with
  | nil => rw [dedup] at h; exact absurd h List.not_mem_nil
  | cons b l ih =>
    rw [dedup] at h
    by_cases hb : b ∈ dedup l
    · simp only [hb, ite_true] at h
      exact List.mem_cons_of_mem _ (ih h)
    · simp only [hb, ite_false] at h
      rcases List.mem_cons.1 h with heq | hrest
      · exact heq ▸ List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hrest)

/-- `frequency_mapt::count_rec` summed over the sources: how often the key `k`
occurs among the disjuncts of the frame's invariants and obligations. -/
noncomputable def freq (L : Lang) (sources : List L.Form) (k : L.Form) : Nat :=
  sumOver (fun src => cnt k (L.disjuncts src)) sources

/-- `frequencies.front()->second`: the largest frequency, `0` for no keys. -/
noncomputable def maxFreq (L : Lang) (sources keys : List L.Form) : Nat :=
  keys.foldl (fun m k => max m (freq L sources k)) 0

/-- The keys of the frequency map: the distinct disjuncts of the obligation
that was given up on (`frequency_mapt::setup_rec`). -/
noncomputable def genKeys (L : Lang) {S : Sys L} (d : Work L S) : List L.Form :=
  dedup (L.disjuncts d.invariant)

/-- The sources the frequencies are counted over: the frame's candidate
invariants and its inferred obligations. -/
noncomputable def genSources {L : Lang} {S : Sys L} (fs : Frames L S)
    (d : Work L S) : List L.Form :=
  (fs d.frame).invariants ++ (fs d.frame).obligations

/-- The disjuncts of maximal frequency — the `disjuncts` vector of
`generalization`. -/
noncomputable def genChosen (L : Lang) {S : Sys L} (fs : Frames L S)
    (d : Work L S) : List L.Form :=
  (genKeys L d).filter fun k =>
    freq L (genSources fs d) k = maxFreq L (genSources fs d) (genKeys L d)

/-- `generalization(frames, dropped, property, solver_options)`: the frames
with one more candidate invariant, or `none` when there is nothing weaker to
try. -/
noncomputable def generalize (L : Lang) {S : Sys L} (fs : Frames L S)
    (d : Work L S) : Option (Frames L S) :=
  if (genKeys L d).isEmpty then
    none
  else if (genChosen L fs d).length < (genKeys L d).length then
    some (addInvariant L fs d.frame (L.disjunction (genChosen L fs d)))
  else
    none

end ChcSolver
