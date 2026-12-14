/-
Module: The laws of `PropIface` are satisfiable

Every theorem here is about an arbitrary `PropIface`, so an inconsistent set
of laws would make all of them vacuous.  `cnfProp` is a concrete
`PropIface`: a list of clauses and a variable counter, with every gate a
fresh variable defined by the clauses of its truth table (Tseitin), and
`cnfProp_laws` is the proof that it satisfies every law.  It is a stand-in
for `cnft`, not a model of it: `cnft` also propagates constants, which the
laws allow but do not require.
-/

import Flattening.Proof.Clauses

namespace Flattening

/-- All bit lists of length `k`. -/
def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBits k).flatMap fun v => [false :: v, true :: v]

theorem mem_allBits : ∀ (v : List Bool), v ∈ allBits v.length
  | [] => by simp [allBits]
  | b :: v => by
    simp only [allBits, List.length_cons, List.mem_flatMap]
    exact ⟨v, mem_allBits v, by cases b <;> simp⟩

/-- The truth-table clause that excludes the input values `v` unless the
output `o` is `g v`. -/
def ttClause (g : List Bool → Bool) (ls : List Lit) (o : Lit) (v : List Bool) : List Lit :=
  (ls.zip v).map (fun p => if p.2 then p.1.not else p.1) ++ [if g v then o else o.not]

/-- The clauses defining `o` as `g` of the inputs. -/
def ttClauses (g : List Bool → Bool) (ls : List Lit) (o : Lit) : List (List Lit) :=
  (allBits ls.length).map (ttClause g ls o)

theorem ttClause_cons (g : List Bool → Bool) (l : Lit) (ls : List Lit) (o : Lit) (b : Bool)
    (v : List Bool) :
    ttClause g (l :: ls) o (b :: v) =
      (if b then l.not else l) :: ttClause (fun w => g (b :: w)) ls o v := by
  simp [ttClause]

theorem clause_ttClause (σ : Asg) (o : Lit) : ∀ (ls : List Lit) (g : List Bool → Bool)
    (v : List Bool), v.length = ls.length →
    (Clause σ (ttClause g ls o v) = true ↔ (ls.map (Lit.eval σ) = v → o.eval σ = g v))
  | [], g, [], _ => by
    simp only [ttClause, List.zip_nil_left, List.map_nil, List.nil_append, Clause_cons,
      Clause_nil, Bool.or_false, List.map_nil, forall_const]
    cases g [] <;> simp
  | l :: ls, g, b :: v, hv => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hv
    rw [ttClause_cons, Clause_cons, Bool.or_eq_true, clause_ttClause σ o ls _ v hv]
    simp only [List.map_cons, List.cons.injEq]
    rcases Bool.eq_false_or_eq_true (l.eval σ) with h | h <;> cases b <;> simp [h]
  | [], _, _ :: _, hv => by simp at hv
  | _ :: _, _, [], hv => by simp at hv

theorem ttClauses_iff (σ : Asg) (g : List Bool → Bool) (ls : List Lit) (o : Lit) :
    Clauses σ (ttClauses g ls o) = true ↔ o.eval σ = g (ls.map (Lit.eval σ)) := by
  have hlen : ∀ v ∈ allBits ls.length, v.length = ls.length := by
    intro v hv
    generalize ls.length = k at hv
    induction k generalizing v with
    | zero => simp [allBits] at hv; simp [hv]
    | succ k ih =>
      simp only [allBits, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hv
      obtain ⟨w, hw, h⟩ := hv
      rcases h with rfl | rfl <;> simp [ih w hw]
  simp only [Clauses, ttClauses, List.all_map, List.all_eq_true, Function.comp]
  constructor
  · intro h
    have hv := mem_allBits (ls.map (Lit.eval σ))
    simp only [List.length_map] at hv
    exact (clause_ttClause σ o ls g _ (by simp)).mp (h _ hv) rfl
  · intro h v hv
    rw [clause_ttClause σ o ls g v (hlen v hv)]
    intro he; rw [h, he]

/-- A fresh variable defined by its truth table. -/
def ttGate (g : List Bool → Bool) (ls : List Lit) (s : Nat × List (List Lit)) :
    Lit × (Nat × List (List Lit)) :=
  (Lit.var s.1 false, (s.1 + 1, s.2 ++ ttClauses g ls (Lit.var s.1 false)))

/-- The state of the concrete back end: the variable count and the clauses. -/
abbrev CnfSt := Nat × List (List Lit)

/-- Its models. -/
def cnfSat (s : CnfSt) (σ : Asg) : Prop := Clauses σ s.2 = true

theorem ttClauses_below {n : Nat} (g : List Bool → Bool) (ls : List Lit) (o : Lit)
    (hls : ∀ l ∈ ls, l.Below n) (ho : o.Below n) : HasBelow.below n (ttClauses g ls o) := by
  intro c hc
  simp only [ttClauses, List.mem_map] at hc
  obtain ⟨v, _, rfl⟩ := hc
  intro l hl
  simp only [ttClause, List.mem_append, List.mem_map, List.mem_singleton] at hl
  rcases hl with ⟨p, hp, rfl⟩ | rfl
  · have := hls p.1 (List.of_mem_zip hp).1
    show Lit.Below n (if p.2 = true then p.1.not else p.1)
    split
    · exact Lit.below_not.mpr this
    · exact this
  · show Lit.Below n (if g v = true then o else o.not)
    split
    · exact ho
    · exact Lit.below_not.mpr ho

theorem GateLaw.congr {St : Type} {next : St → Nat} {sat : St → Asg → Prop} {s : St}
    {r : Lit × St} {f f' : Asg → Bool} (h : GateLaw next sat s r f) (hf : ∀ σ, f σ = f' σ) :
    GateLaw next sat s r f' where
  next_le := h.next_le
  below := h.below
  isLocal := h.isLocal
  sound := fun σ hσ => let ⟨h0, h1⟩ := h.sound σ hσ; ⟨h0, h1.trans (hf σ)⟩
  ext := h.ext

theorem ttGate_law (g : List Bool → Bool) (ls : List Lit) (s : CnfSt)
    (hls : ∀ l ∈ ls, l.Below s.1) :
    GateLaw Prod.fst cnfSat s (ttGate g ls s) (fun σ => g (ls.map (Lit.eval σ))) where
  next_le := Nat.le_succ _
  below := Nat.lt_succ_self _
  isLocal := by
    intro hl σ σ' ha
    have hb : HasBelow.below (s.1 + 1) (ttClauses g ls (Lit.var s.1 false)) :=
      ttClauses_below g ls _ (fun l h => (hls l h).mono (Nat.le_succ _)) (Nat.lt_succ_self _)
    simp only [cnfSat, ttGate, Clauses_append, Bool.and_eq_true]
    rw [Clauses_agree ha hb]
    have := hl σ σ' (ha.mono (Nat.le_succ _))
    simp only [cnfSat] at this
    rw [this]
  sound := by
    intro σ hσ
    simp only [cnfSat, ttGate, Clauses_append, Bool.and_eq_true] at hσ
    exact ⟨hσ.1, (ttClauses_iff σ g ls _).mp hσ.2⟩
  ext := by
    intro hl σ hσ
    have hag := Asg.agree_set σ (g (ls.map (Lit.eval σ))) (Nat.le_refl s.1)
    refine ⟨_, hag, ?_⟩
    simp only [cnfSat, ttGate, Clauses_append, Bool.and_eq_true]
    refine ⟨(hl σ _ hag).mp hσ, (ttClauses_iff _ g ls _).mpr ?_⟩
    have : ls.map (Lit.eval (σ.set s.1 (g (ls.map (Lit.eval σ))))) = ls.map (Lit.eval σ) := by
      apply List.map_congr_left
      intro l hl'; exact (Lit.eval_agree hag (hls l hl')).symm
    rw [this]; simp

/-- A concrete `propt`: Tseitin clauses for every gate. -/
def cnfProp : PropIface where
  St := CnfSt
  next := Prod.fst
  sat := cnfSat
  hasSetTo := true
  cnfWell := true
  land a b := ttGate (fun v => v.getD 0 false && v.getD 1 false) [a, b]
  lor a b := ttGate (fun v => v.getD 0 false || v.getD 1 false) [a, b]
  lxor a b := ttGate (fun v => xor (v.getD 0 false) (v.getD 1 false)) [a, b]
  lequal a b := ttGate (fun v => v.getD 0 false == v.getD 1 false) [a, b]
  limplies a b := ttGate (fun v => !v.getD 0 false || v.getD 1 false) [a, b]
  lselect a b c := ttGate (fun v => if v.getD 0 false then v.getD 1 false else v.getD 2 false)
    [a, b, c]
  landL l := ttGate (fun v => v.all id) l
  lorL l := ttGate (fun v => v.any id) l
  newVar s := (s.1 + 1, s.2)
  lcnf c s := (s.1, s.2 ++ [c])
  lsetTo l b s := (s.1, s.2 ++ [[if b then l else l.not]])
  setEqual a b s := (s.1, s.2 ++ [[a.not, b], [a, b.not]])
  land_law s a b ha hb := (ttGate_law _ [a, b] s (by simp [ha, hb])).congr fun _ => rfl
  lor_law s a b ha hb := (ttGate_law _ [a, b] s (by simp [ha, hb])).congr fun _ => rfl
  lxor_law s a b ha hb := (ttGate_law _ [a, b] s (by simp [ha, hb])).congr fun _ => rfl
  lequal_law s a b ha hb := (ttGate_law _ [a, b] s (by simp [ha, hb])).congr fun _ => rfl
  limplies_law s a b ha hb := (ttGate_law _ [a, b] s (by simp [ha, hb])).congr fun _ => rfl
  lselect_law s a b c ha hb hc :=
    (ttGate_law _ [a, b, c] s (by simp [ha, hb, hc])).congr fun _ => rfl
  landL_law s l hl := (ttGate_law _ l s hl).congr fun σ => by simp [List.all_map]
  lorL_law s l hl := (ttGate_law _ l s hl).congr fun σ => by simp [List.any_map]
  newVar_next _ := rfl
  newVar_sat _ _ := Iff.rfl
  lcnf_next _ _ := rfl
  lcnf_sat c s σ := by
    show Clauses σ (s.2 ++ [c]) = true ↔ Clauses σ s.2 = true ∧ _
    simp [Clauses_append, Clause_iff]
  lsetTo_next _ _ _ := rfl
  lsetTo_sat l b s σ := by
    show Clauses σ (s.2 ++ _) = true ↔ Clauses σ s.2 = true ∧ _
    cases b <;> cases h : l.eval σ <;> simp [Clauses_append, h]
  setEqual_next _ _ _ := rfl
  setEqual_sat a b s σ := by
    show Clauses σ (s.2 ++ _) = true ↔ Clauses σ s.2 = true ∧ _
    cases h1 : a.eval σ <;> cases h2 : b.eval σ <;> simp [Clauses_append, h1, h2]

/-- The empty formula is local, so every theorem applies to `cnfProp`
started from scratch. -/
theorem cnfProp_empty_local : cnfProp.Local ((0, []) : CnfSt) := by
  intro σ σ' _; exact Iff.rfl

end Flattening
