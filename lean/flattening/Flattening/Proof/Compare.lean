/-
Module: `lt_or_le` and `rel`

`ltOrLe_enc`: for every width, both representations, `<` and `<=`, and
both encodings (`COMPACT_LT_OR_LE` with `cnf_handled_well()`, and the
`carry_out` encoding otherwise), the literal `lt_or_le` returns is the
comparison of the two values.
-/

import Flattening.Proof.Lex
import Flattening.Impl.Compare

namespace Flattening

variable (P : PropIface)

/-- The comparison `lt_or_le` is to compute. -/
def cmpSpec (orEqual : Bool) (rep : Rep) (σ : Asg) (a b : Bv) : Bool :=
  match rep with
  | .unsigned =>
    if orEqual then decide (toNat σ a ≤ toNat σ b) else decide (toNat σ a < toNat σ b)
  | .signed =>
    if orEqual then decide (toInt σ a ≤ toInt σ b) else decide (toInt σ a < toInt σ b)

/-! ## Indexing -/

theorem litAt_eval (σ : Asg) (v : Bv) (i : Nat) :
    (litAt v i).eval σ = bitFn (bits σ v) i := by
  simp only [litAt, bitFn, bits, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases v[i]? <;> rfl

theorem litAt_below {n : Nat} {v : Bv} (h : HasBelow.below n v) (i : Nat) :
    (litAt v i).Below n := by
  simp only [litAt, List.getD_eq_getElem?_getD]
  cases hv : v[i]? with
  | none => trivial
  | some l => exact h l (List.mem_of_getElem? hv)

theorem lex_toNat (σ : Asg) (a b : Bv) (orEqual : Bool) (hl : a.length = b.length)
    (hne : a ≠ []) :
    lexCmp (bitFn (bits σ a)) (bitFn (bits σ b)) orEqual (a.length - 1) =
      cmpSpec orEqual .unsigned σ a b := by
  have hb : b ≠ [] := by intro h; rw [h] at hl; exact hne (List.length_eq_zero_iff.mp hl)
  rw [lex_val]
  have h1 := valUpTo_bitFn (bits σ a) (by simpa [bits] using hne)
  have h2 := valUpTo_bitFn (bits σ b) (by simpa [bits] using hb)
  simp only [length_bits] at h1 h2
  rw [hl] at h1 ⊢
  simp only [h1, h2, cmpSpec, toNat]
  cases orEqual <;> rfl

/-! ## The clauses, as bits -/

section Clauses

variable (σ : Asg) (cb a b : Bv) (r : Lit)

theorem ltResultClauses_iff (i : Nat) :
    Clauses σ (ltResultClauses cb a b r i) = true ↔
      ((litAt cb i).eval σ = true → (litAt a i).eval σ ≠ (litAt b i).eval σ →
        r.eval σ = (!(litAt a i).eval σ && (litAt b i).eval σ)) := by
  simp only [ltResultClauses, Clauses_cons, Clause_cons, Clause_nil, Clauses_nil, Lit.eval_not]
  generalize (litAt cb i).eval σ = p
  generalize (litAt a i).eval σ = q
  generalize (litAt b i).eval σ = t
  generalize r.eval σ = u
  revert p q t u; decide

theorem ltUnsignedResultLoop_iff : ∀ k,
    Clauses σ (ltUnsignedResultLoop cb a b r k) = true ↔
      ∀ i, i ≤ k → Clauses σ (ltResultClauses cb a b r i) = true
  | 0 => by
    simp only [ltUnsignedResultLoop]
    constructor
    · intro h i hi; rw [Nat.le_zero.mp hi]; exact h
    · intro h; exact h 0 (Nat.le_refl 0)
  | k + 1 => by
    simp only [ltUnsignedResultLoop, Clauses_append, Bool.and_eq_true,
      ltUnsignedResultLoop_iff k]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_or_eq_of_le hi with h | h
      · exact h2 i (by omega)
      · rw [h]; exact h1
    · intro h; exact ⟨h (k + 1) (Nat.le_refl _), fun i hi => h i (by omega)⟩

/-- The skipping loop of the signed case has the same models: a clause
`!cb[i] ∨ …` with `cb[i]` constant false is true. -/
theorem ltSignedResultLoop_eq : ∀ k,
    Clauses σ (ltSignedResultLoop cb a b r k) = Clauses σ (ltUnsignedResultLoop cb a b r k)
  | 0 => by
    simp only [ltSignedResultLoop, ltUnsignedResultLoop]
    split
    · next h =>
      have := Lit.isFalse_eval h σ
      simp [ltResultClauses, this]
    · rfl
  | k + 1 => by
    simp only [ltSignedResultLoop, ltUnsignedResultLoop, Clauses_append,
      ltSignedResultLoop_eq k]
    congr 1
    split
    · next h =>
      have := Lit.isFalse_eval h σ
      simp [ltResultClauses, this]
    · rfl

theorem ltChainClauses_iff : ∀ k,
    Clauses σ (ltChainClauses cb a b k) = true ↔
      ∀ i, i < k → (litAt cb (i + 1)).eval σ = true →
        (litAt a (i + 1)).eval σ = (litAt b (i + 1)).eval σ → (litAt cb i).eval σ = true
  | 0 => by simp [ltChainClauses]
  | k + 1 => by
    simp only [ltChainClauses, Clauses_cons, Clause_cons, Clause_nil, Lit.eval_not,
      Bool.and_eq_true, ltChainClauses_iff k]
    have hstep : ((!(litAt cb (k + 1)).eval σ || (!(litAt a (k + 1)).eval σ ||
        (!(litAt b (k + 1)).eval σ || ((litAt cb k).eval σ || false)))) = true ∧
        (!(litAt cb (k + 1)).eval σ || ((litAt a (k + 1)).eval σ ||
        ((litAt b (k + 1)).eval σ || ((litAt cb k).eval σ || false)))) = true) ↔
        ((litAt cb (k + 1)).eval σ = true →
          (litAt a (k + 1)).eval σ = (litAt b (k + 1)).eval σ → (litAt cb k).eval σ = true) := by
      generalize (litAt cb (k + 1)).eval σ = p
      generalize (litAt a (k + 1)).eval σ = q
      generalize (litAt b (k + 1)).eval σ = t
      generalize (litAt cb k).eval σ = u
      revert p q t u; decide
    constructor
    · rintro ⟨h1, h2, h3⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | h
      · exact h3 i h
      · rw [h]; exact hstep.mp ⟨h1, h2⟩
    · intro h
      have := hstep.mpr (h k (Nat.lt_succ_self k))
      exact ⟨this.1, this.2, fun i hi => h i (by omega)⟩

theorem ltBaseClauses_iff (orEqual : Bool) :
    Clauses σ (ltBaseClauses orEqual cb a b r) = true ↔
      ((litAt cb 0).eval σ = true → (litAt a 0).eval σ = (litAt b 0).eval σ →
        r.eval σ = orEqual) := by
  cases orEqual <;>
    simp only [ltBaseClauses, Bool.false_eq_true, ite_true, ite_false, Clauses_cons, Clause_cons,
      Clause_nil, Clauses_nil, Lit.eval_not] <;>
    generalize (litAt cb 0).eval σ = p <;>
    generalize (litAt a 0).eval σ = q <;>
    generalize (litAt b 0).eval σ = t <;>
    generalize r.eval σ = u <;>
    revert p q t u <;> decide

/-- The three groups of clauses are `ChainOk`. -/
theorem chainClauses_iff (orEqual : Bool) (k : Nat) :
    Clauses σ (ltUnsignedResultLoop cb a b r k ++ ltChainClauses cb a b k ++
      ltBaseClauses orEqual cb a b r) = true ↔
      ChainOk (fun i => (litAt a i).eval σ) (fun i => (litAt b i).eval σ)
        (fun i => (litAt cb i).eval σ) (r.eval σ) orEqual k := by
  simp only [Clauses_append, Bool.and_eq_true, ltUnsignedResultLoop_iff, ltResultClauses_iff,
    ltChainClauses_iff, ltBaseClauses_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

end Clauses

theorem ChainOk.congr {A A' B B' cb cb' : Nat → Bool} {r orEqual : Bool} {k : Nat}
    (h : ChainOk A B cb r orEqual k) (hA : ∀ i, i ≤ k → A i = A' i)
    (hB : ∀ i, i ≤ k → B i = B' i) (hc : ∀ i, i ≤ k → cb i = cb' i) :
    ChainOk A' B' cb' r orEqual k where
  res := fun i hi hcb hne => by
    rw [← hA i hi, ← hB i hi]
    exact h.res i hi (by rw [hc i hi]; exact hcb) (by rwa [hA i hi, hB i hi])
  chain := fun i hi hcb he => by
    rw [← hc i (by omega)]
    exact h.chain i hi (by rw [hc (i + 1) hi]; exact hcb)
      (by rw [hA (i + 1) hi, hB (i + 1) hi]; exact he)
  base := fun hcb he => h.base (by rw [hc 0 (Nat.zero_le _)]; exact hcb)
    (by rw [hA 0 (Nat.zero_le _), hB 0 (Nat.zero_le _)]; exact he)

theorem lexCmp_congr {A A' B B' : Nat → Bool} (orEqual : Bool) :
    ∀ k, (∀ i, i ≤ k → A i = A' i) → (∀ i, i ≤ k → B i = B' i) →
      lexCmp A B orEqual k = lexCmp A' B' orEqual k
  | 0, hA, hB => by simp only [lexCmp, hA 0 (Nat.le_refl 0), hB 0 (Nat.le_refl 0)]
  | k + 1, hA, hB => by
    simp only [lexCmp, hA (k + 1) (Nat.le_refl _), hB (k + 1) (Nat.le_refl _),
      lexCmp_congr orEqual k (fun i hi => hA i (by omega)) (fun i hi => hB i (by omega))]

/-! ## The compact unsigned encoding -/

theorem ltClauses_below {n : Nat} {cb a b : Bv} {r : Lit} {orEqual : Bool} {k : Nat}
    (hcb : ∀ i, (litAt cb i).Below n) (ha : ∀ i, (litAt a i).Below n)
    (hb : ∀ i, (litAt b i).Below n) (hr : r.Below n) :
    HasBelow.below n (ltUnsignedResultLoop cb a b r k ++ ltChainClauses cb a b k ++
      ltBaseClauses orEqual cb a b r) := by
  have hres : ∀ i, HasBelow.below n (ltResultClauses cb a b r i) := by
    intro i; simp [ltResultClauses, hcb i, ha i, hb i, hr]
  have hloop : ∀ k, HasBelow.below n (ltUnsignedResultLoop cb a b r k) := by
    intro k; induction k with
    | zero => exact hres 0
    | succ k ih => simp only [ltUnsignedResultLoop, HasBelow.list_append]; exact ⟨hres _, ih⟩
  have hchain : ∀ k, HasBelow.below n (ltChainClauses cb a b k) := by
    intro k; induction k with
    | zero => simp [ltChainClauses]
    | succ k ih => simp [ltChainClauses, hcb, ha, hb]; exact ih
  simp only [HasBelow.list_append]
  refine ⟨⟨hloop k, hchain k⟩, ?_⟩
  cases orEqual <;> simp [ltBaseClauses, hcb, ha, hb, hr]

theorem litAt_fresh (n k : Nat) (i : Nat) (hi : i < k) :
    litAt ((List.range k).map (fun j => Lit.var (n + j) false) ++ [Lit.const true]) i =
      Lit.var (n + i) false := by
  simp only [litAt, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [hi])]
  simp [hi]

theorem litAt_fresh_top (n k : Nat) :
    litAt ((List.range k).map (fun j => Lit.var (n + j) false) ++ [Lit.const true]) k =
      Lit.const true := by
  simp [litAt, List.getD_eq_getElem?_getD]

theorem litAt_fresh_below (n k : Nat) (i : Nat) :
    (litAt ((List.range k).map (fun j => Lit.var (n + j) false) ++ [Lit.const true]) i).Below
      (n + k + 1) := by
  rcases Nat.lt_or_ge i k with h | h
  · rw [litAt_fresh n k i h]; show n + i < n + k + 1; omega
  · rcases Nat.lt_or_eq_of_le h with h' | h'
    · simp only [litAt, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp; omega)]
      trivial
    · rw [← h', litAt_fresh_top]; trivial

theorem ltUnsignedFrom_enc {s : P.St} {a b : Bv} (orEqual : Bool) (k : Nat)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (ltUnsignedFrom P orEqual a b k s) (fun _ => True)
      (fun σ o => o.eval σ = lexCmp (fun i => (litAt a i).eval σ)
        (fun i => (litAt b i).eval σ) orEqual k) := by
  unfold ltUnsignedFrom
  simp only [PropIface.newVariable, newVariables_fst, newVariables_next]
  generalize hn : P.next s = n at ha hb
  have hnext : P.next (P.newVar (newVariables P k s).2) = P.next s + (k + 1) := by
    rw [P.newVar_next, newVariables_next]; omega
  apply fresh_clauses P (m := k + 1) hnext
  · intro σ; rw [P.newVar_sat, newVariables_sat]
  · rw [hn]
    refine ltClauses_below (fun i => ?_) (fun i => (litAt_below ha i).mono (by omega))
      (fun i => (litAt_below hb i).mono (by omega)) (by show n + k < n + (k + 1); omega)
    have := litAt_fresh_below n k i; rwa [Nat.add_assoc] at this
  · rw [hn]; show n + k < n + (k + 1); omega
  · intro σ h
    rw [chainClauses_iff] at h
    exact chain_sound h k (Nat.le_refl k) (by rw [litAt_fresh_top]; rfl)
  · intro σ
    rw [hn]
    let A := fun i => (litAt a i).eval σ
    let B := fun i => (litAt b i).eval σ
    let σ' : Asg := fun v =>
      if v < n then σ v
      else if v < n + k then cbChoice A B k (v - n)
      else if v = n + k then lexCmp A B orEqual k
      else σ v
    have hag : Agree n σ σ' := by intro v hv; simp [σ', hv]
    refine ⟨σ', hag, ?_⟩
    rw [chainClauses_iff]
    have hok := chain_ext A B orEqual k
    have hr : (Lit.var (n + k) false).eval σ' = lexCmp A B orEqual k := by
      simp only [σ', Lit.eval_var_false]
      rw [ite_neg' (by omega), ite_neg' (by omega)]; simp
    rw [hr]
    refine hok.congr (fun i _ => Lit.eval_agree hag (litAt_below ha i))
      (fun i _ => Lit.eval_agree hag (litAt_below hb i)) ?_
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with h | h
    · rw [litAt_fresh n k i h]
      simp only [σ', Lit.eval_var_false]
      rw [ite_neg' (by omega), ite_pos' (by omega), Nat.add_sub_cancel_left]
    · rw [h, litAt_fresh_top, cbChoice_top]; rfl

theorem ltUnsignedScan_enc {a b : Bv} (orEqual : Bool) : ∀ (i : Nat) (s : P.St),
    HasBelow.below (P.next s) a → HasBelow.below (P.next s) b →
    Encodes P s (ltUnsignedScan P orEqual a b i s) (fun _ => True)
      (fun σ o => o.eval σ = lexCmp (fun j => (litAt a j).eval σ)
        (fun j => (litAt b j).eval σ) orEqual i)
  | 0, s, ha, hb => by
    simp only [ltUnsignedScan]
    have ha0 := Lit.below_not.mpr (litAt_below ha 0)
    have hb0 := litAt_below hb 0
    cases orEqual with
    | true =>
      refine (P.lor_enc ha0 hb0).mono fun σ _ e => ?_
      rw [e, Lit.eval_not]; simp only [lexCmp]
      cases (litAt a 0).eval σ <;> cases (litAt b 0).eval σ <;> rfl
    | false =>
      refine (P.land_enc ha0 hb0).mono fun σ _ e => ?_
      rw [e, Lit.eval_not]; simp only [lexCmp]
      cases (litAt a 0).eval σ <;> cases (litAt b 0).eval σ <;> rfl
  | i + 1, s, ha, hb => by
    simp only [ltUnsignedScan]
    by_cases he : litAt a (i + 1) = litAt b (i + 1)
    · rw [ite_pos' he]
      refine (ltUnsignedScan_enc orEqual i s ha hb).mono fun σ _ e => ?_
      rw [e]; simp [lexCmp, he]
    · rw [ite_neg' he]
      by_cases h1 : ((litAt a (i + 1)).isFalse && (litAt b (i + 1)).isTrue) = true
      · rw [ite_pos' h1]
        refine Encodes.pure trivial fun σ => ?_
        simp only [Bool.and_eq_true] at h1
        simp [lexCmp, Lit.isFalse_eval h1.1, Lit.isTrue_eval h1.2]
      · rw [ite_neg' h1]
        by_cases h2 : ((litAt a (i + 1)).isTrue && (litAt b (i + 1)).isFalse) = true
        · rw [ite_pos' h2]
          refine Encodes.pure trivial fun σ => ?_
          simp only [Bool.and_eq_true] at h2
          simp [lexCmp, Lit.isTrue_eval h2.1, Lit.isFalse_eval h2.2]
        · rw [ite_neg' h2]
          exact ltUnsignedFrom_enc P orEqual (i + 1) ha hb

theorem ltOrLe_unsigned_compact {s : P.St} {a b : Bv} (orEqual : Bool) (hl : a.length = b.length)
    (hne : a ≠ []) (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (ltUnsignedScan P orEqual a b (a.length - 1) s) (fun _ => True)
      (fun σ o => o.eval σ = cmpSpec orEqual .unsigned σ a b) := by
  refine (ltUnsignedScan_enc P orEqual _ s ha hb).mono fun σ _ e => ?_
  rw [e, ← lex_toNat σ a b orEqual hl hne]
  simp only [litAt_eval]

/-! ## The compact signed encoding -/

theorem cmpSpec_signed (orEqual : Bool) (σ : Asg) {La Lb : Bv} {ta tb : Lit}
    (hl : La.length = Lb.length) :
    cmpSpec orEqual .signed σ (La ++ [ta]) (Lb ++ [tb]) =
      if ta.eval σ = tb.eval σ then cmpSpec orEqual .unsigned σ La Lb else ta.eval σ := by
  have hl' : (bits σ La).length = (bits σ Lb).length := by simp [hl]
  simp only [cmpSpec, toInt, toNat, bits_append, bits_cons, bits_nil]
  cases orEqual with
  | true =>
    simp only [ite_true]
    simp only [sval_le_iff _ _ _ _ hl']
    rcases Bool.eq_false_or_eq_true (ta.eval σ) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (tb.eval σ) with h2 | h2 <;> simp [h1, h2] <;>
      exact decide_eq_decide.mpr Iff.rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    simp only [sval_lt_iff _ _ _ _ hl']
    rcases Bool.eq_false_or_eq_true (ta.eval σ) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (tb.eval σ) with h2 | h2 <;> simp [h1, h2] <;>
      exact decide_eq_decide.mpr Iff.rfl

theorem litAt_concat_low (L : Bv) (t : Lit) {i : Nat} (hi : i < L.length) :
    litAt (L ++ [t]) i = litAt L i := by
  simp only [litAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem litAt_set (L : Bv) (j : Nat) (x : Lit) (hj : j < L.length) (i : Nat) :
    litAt (L.set j x) i = if i = j then x else litAt L i := by
  simp only [litAt, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : j = i
  · subst h; simp [hj]
  · simp [h, Ne.symm h]

theorem top4_iff (σ : Asg) (t0 t1 fc r : Lit) :
    Clauses σ [[t0, t1, fc], [t0, t1.not, r.not], [t0.not, t1, r], [t0.not, t1.not, fc]] = true ↔
      ((t0.eval σ = t1.eval σ → fc.eval σ = true) ∧
        (t0.eval σ ≠ t1.eval σ → r.eval σ = t0.eval σ)) := by
  simp only [Clauses_cons, Clause_cons, Clause_nil, Clauses_nil, Lit.eval_not]
  generalize t0.eval σ = p
  generalize t1.eval σ = q
  generalize fc.eval σ = u
  generalize r.eval σ = w
  revert p q u w; decide

/-- `firstComp` is the sign-equality test whenever it is not the fresh
variable `compareBelow[start]`.  This is what makes the replacement sound:
when the signs differ, `firstComp` is false or free, so the low-bit clauses
never contradict the sign clauses. -/
theorem firstComp_cases (t0 t1 fresh : Lit) :
    let fc := if t0.isFalse then t1.not
      else if t0.isTrue then t1
      else if t1.isFalse then t0.not
      else if t1.isTrue then t0
      else fresh
    fc = fresh ∨ ∀ σ, fc.eval σ = (t0.eval σ == t1.eval σ) := by
  intro fc
  by_cases h1 : t0.isFalse = true
  · right; intro σ; simp only [fc, h1, ite_true, Lit.eval_not, Lit.isFalse_eval h1]
    cases t1.eval σ <;> rfl
  · by_cases h2 : t0.isTrue = true
    · right; intro σ; simp only [fc, h1, h2, Bool.false_eq_true, ite_true, ite_false,
        Lit.isTrue_eval h2]
      cases t1.eval σ <;> rfl
    · by_cases h3 : t1.isFalse = true
      · right; intro σ; simp only [fc, h1, h2, h3, Bool.false_eq_true, ite_true, ite_false,
          Lit.eval_not, Lit.isFalse_eval h3]
        cases t0.eval σ <;> rfl
      · by_cases h4 : t1.isTrue = true
        · right; intro σ; simp only [fc, h1, h2, h3, h4, Bool.false_eq_true, ite_true,
            ite_false, Lit.isTrue_eval h4]
          cases t0.eval σ <;> rfl
        · left; simp only [fc, h1, h2, h3, h4, Bool.false_eq_true, ite_false]

theorem ChainOk.allFalse {A B cb : Nat → Bool} {r orEqual : Bool} {k : Nat}
    (h : ∀ i, i ≤ k → cb i = false) : ChainOk A B cb r orEqual k where
  res := fun i hi hc _ => by rw [h i hi] at hc; cases hc
  chain := fun i hi hc _ => by rw [h (i + 1) hi] at hc; cases hc
  base := fun hc _ => by rw [h 0 (Nat.zero_le _)] at hc; cases hc

theorem litAt_range (N n i : Nat) (hi : i < n) :
    litAt ((List.range n).map (fun j => Lit.var (N + j) false)) i = Lit.var (N + i) false := by
  simp [litAt, List.getD_eq_getElem?_getD, hi]

theorem litAt_range_below (N n i : Nat) :
    (litAt ((List.range n).map (fun j => Lit.var (N + j) false)) i).Below (N + n) := by
  rcases Nat.lt_or_ge i n with h | h
  · rw [litAt_range N n i h]; show N + i < N + n; omega
  · simp only [litAt, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp; omega)]
    trivial

theorem ltSignedLoop_below {n : Nat} {cb a b : Bv} {r : Lit}
    (hcb : ∀ i, (litAt cb i).Below n) (ha : ∀ i, (litAt a i).Below n)
    (hb : ∀ i, (litAt b i).Below n) (hr : r.Below n) :
    ∀ k, HasBelow.below n (ltSignedResultLoop cb a b r k) := by
  have hres : ∀ i, HasBelow.below n (ltResultClauses cb a b r i) := by
    intro i; simp [ltResultClauses, hcb i, ha i, hb i, hr]
  intro k
  induction k with
  | zero =>
    simp only [ltSignedResultLoop]
    split
    · simp
    · exact hres 0
  | succ k ih =>
    simp only [ltSignedResultLoop, HasBelow.list_append]
    refine ⟨?_, ih⟩
    split
    · simp
    · exact hres _

theorem ltSignedCompact_enc {s : P.St} {La Lb : Bv} {ta tb : Lit} (orEqual : Bool)
    (hl : La.length = Lb.length) (hne : La ≠ [])
    (ha : HasBelow.below (P.next s) (La ++ [ta])) (hb : HasBelow.below (P.next s) (Lb ++ [tb])) :
    Encodes P s (ltSignedCompact P orEqual (La ++ [ta]) (Lb ++ [tb]) s) (fun _ => True)
      (fun σ o => o.eval σ = cmpSpec orEqual .signed σ (La ++ [ta]) (Lb ++ [tb])) := by
  have hn : 0 < La.length := List.length_pos_iff.mpr hne
  have hta : ta.Below (P.next s) := by
    rw [Bv.below_append] at ha; exact ha.2 ta (List.mem_singleton_self _)
  have htb : tb.Below (P.next s) := by
    rw [Bv.below_append] at hb; exact hb.2 tb (List.mem_singleton_self _)
  unfold ltSignedCompact
  simp only [signBit_concat, List.length_append, List.length_singleton, Nat.add_sub_cancel,
    PropIface.newVariable, newVariables_fst, newVariables_next]
  rw [show La.length + 1 - 2 = La.length - 1 by omega]
  generalize hN : P.next s = N at ha hb hta htb
  generalize hst : La.length - 1 = start
  have hstart : start < La.length := by omega
  have hstn : start + 1 = La.length := by omega
  generalize hV : (List.range La.length).map (fun j => Lit.var (N + j) false) = V
  have hVlen : V.length = La.length := by rw [← hV]; simp
  have hfresh : litAt V start = Lit.var (N + start) false := by rw [← hV]; exact litAt_range N _ _ hstart
  rw [hfresh]
  generalize hfc : (if ta.isFalse = true then tb.not else if ta.isTrue = true then tb
    else if tb.isFalse = true then ta.not else if tb.isTrue = true then ta
    else Lit.var (N + start) false) = fc
  have hfcases := firstComp_cases ta tb (Lit.var (N + start) false)
  simp only [hfc] at hfcases
  have hnext : P.next (P.newVar (newVariables P La.length s).2) = N + (La.length + 1) := by
    rw [P.newVar_next, newVariables_next, hN]; omega
  rw [← hN] at hnext ⊢
  have hfcb : fc.Below (N + La.length) := by
    rw [← hfc]
    have h1 := hta.mono (Nat.le_add_right N La.length)
    have h2 := htb.mono (Nat.le_add_right N La.length)
    repeat' split
    all_goals first
      | exact Lit.below_not.mpr h1 | exact Lit.below_not.mpr h2 | exact h1 | exact h2
      | (show N + start < N + La.length; omega)
  have hcb : ∀ i, (litAt (V.set start fc) i).Below (N + (La.length + 1)) := by
    intro i
    rw [litAt_set V start fc (by omega) i]
    split
    · exact hfcb.mono (by omega)
    · rw [← hV]; exact (litAt_range_below N _ i).mono (by omega)
  have ha' : ∀ i, (litAt (La ++ [ta]) i).Below (N + (La.length + 1)) :=
    fun i => (litAt_below ha i).mono (by omega)
  have hb' : ∀ i, (litAt (Lb ++ [tb]) i).Below (N + (La.length + 1)) :=
    fun i => (litAt_below hb i).mono (by omega)
  have hr : (Lit.var (N + La.length) false).Below (N + (La.length + 1)) := by
    show N + La.length < N + (La.length + 1); omega
  apply fresh_clauses P (m := La.length + 1) hnext
  · intro σ; rw [P.newVar_sat, newVariables_sat]
  · rw [hN]
    have hrest := ltClauses_below (orEqual := orEqual) (k := start) hcb ha' hb' hr
    simp only [HasBelow.list_append] at hrest ⊢
    refine ⟨⟨⟨?_, ltSignedLoop_below hcb ha' hb' hr start⟩, hrest.1.2⟩, hrest.2⟩
    have hta2 := hta.mono (show N ≤ N + (La.length + 1) by omega)
    have htb2 := htb.mono (show N ≤ N + (La.length + 1) by omega)
    have hfc2 := hfcb.mono (show N + La.length ≤ N + (La.length + 1) by omega)
    simp [hta2, htb2, hfc2, hr]
  · rw [hN]; exact hr
  · intro σ h
    rw [hN] at h ⊢
    simp only [Clauses_append, Bool.and_eq_true] at h
    obtain ⟨⟨⟨htop, hloop⟩, hch⟩, hbase⟩ := h
    rw [top4_iff] at htop
    rw [ltSignedResultLoop_eq] at hloop
    have hok := (chainClauses_iff σ (V.set start fc) (La ++ [ta]) (Lb ++ [tb])
      (Lit.var (N + La.length) false) orEqual start).mp (by simp only [Clauses_append, hloop, hch, hbase, Bool.and_self])
    rw [cmpSpec_signed orEqual σ hl]
    by_cases heq : ta.eval σ = tb.eval σ
    · rw [ite_pos' heq]
      have hcbs : (litAt (V.set start fc) start).eval σ = true := by
        rw [litAt_set V start fc (by omega), ite_pos' rfl]; exact htop.1 heq
      rw [chain_sound hok start (Nat.le_refl _) hcbs]
      rw [← lex_toNat σ La Lb orEqual hl hne, hst]
      apply lexCmp_congr
      · intro i hi; rw [litAt_concat_low La ta (by omega), litAt_eval]
      · intro i hi; rw [litAt_concat_low Lb tb (by omega), litAt_eval]
    · rw [ite_neg' heq]; exact htop.2 heq
  · intro σ
    rw [hN]
    let A := fun i => (litAt (La ++ [ta]) i).eval σ
    let B := fun i => (litAt (Lb ++ [tb]) i).eval σ
    let eqs := (ta.eval σ == tb.eval σ)
    let res := cmpSpec orEqual .signed σ (La ++ [ta]) (Lb ++ [tb])
    let σ' : Asg := fun v =>
      if v < N then σ v
      else if v < N + start then (if eqs then cbChoice A B start (v - N) else false)
      else if v = N + start then eqs
      else if v = N + La.length then res
      else σ v
    have hag : Agree N σ σ' := by intro v hv; simp [σ', hv]
    refine ⟨σ', hag, ?_⟩
    have hta' : ta.eval σ' = ta.eval σ := (Lit.eval_agree hag hta).symm
    have htb' : tb.eval σ' = tb.eval σ := (Lit.eval_agree hag htb).symm
    have hfc' : fc.eval σ' = eqs := by
      rcases hfcases with h | h
      · rw [h]; simp only [σ', Lit.eval_var_false]
        rw [ite_neg' (by omega), ite_neg' (by omega)]; simp
      · rw [h σ', hta', htb']
    have hr' : (Lit.var (N + La.length) false).eval σ' = res := by
      simp only [σ', Lit.eval_var_false]
      rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega)]; simp
    have hcb' : ∀ i, i ≤ start →
        (litAt (V.set start fc) i).eval σ' = (if eqs then cbChoice A B start i else false) := by
      intro i hi
      rw [litAt_set V start fc (by omega)]
      rcases Nat.lt_or_eq_of_le hi with h | h
      · rw [ite_neg' (by omega), ← hV, litAt_range N _ i (by omega)]
        simp only [σ', Lit.eval_var_false]
        rw [ite_neg' (by omega), ite_pos' (by omega), Nat.add_sub_cancel_left]
      · subst h
        rw [ite_pos' rfl, hfc', cbChoice_top]
        cases eqs <;> rfl
    have hres : res = if ta.eval σ = tb.eval σ then lexCmp A B orEqual start else ta.eval σ := by
      simp only [res]
      rw [cmpSpec_signed orEqual σ hl]
      split
      · rw [← lex_toNat σ La Lb orEqual hl hne, hst]
        apply lexCmp_congr
        · intro i hi; simp only [A]; rw [litAt_concat_low La ta (by omega), litAt_eval]
        · intro i hi; simp only [B]; rw [litAt_concat_low Lb tb (by omega), litAt_eval]
      · rfl
    have hok : ChainOk (fun i => (litAt (La ++ [ta]) i).eval σ')
        (fun i => (litAt (Lb ++ [tb]) i).eval σ')
        (fun i => (litAt (V.set start fc) i).eval σ')
        ((Lit.var (N + La.length) false).eval σ') orEqual start := by
      rw [hr']
      have hA : ∀ i, i ≤ start → A i = (litAt (La ++ [ta]) i).eval σ' :=
        fun i _ => Lit.eval_agree hag (litAt_below ha i)
      have hB : ∀ i, i ≤ start → B i = (litAt (Lb ++ [tb]) i).eval σ' :=
        fun i _ => Lit.eval_agree hag (litAt_below hb i)
      by_cases he : ta.eval σ = tb.eval σ
      · have heqs : eqs = true := by simp [eqs, he]
        rw [hres, ite_pos' he]
        refine (chain_ext A B orEqual start).congr hA hB ?_
        intro i hi; rw [hcb' i hi, heqs]; rfl
      · have heqs : eqs = false := by simp [eqs, he]
        refine ChainOk.allFalse ?_
        intro i hi; rw [hcb' i hi, heqs]; rfl
    have hchain := (chainClauses_iff σ' (V.set start fc) (La ++ [ta]) (Lb ++ [tb])
      (Lit.var (N + La.length) false) orEqual start).mpr hok
    simp only [Clauses_append, Bool.and_eq_true] at hchain ⊢
    obtain ⟨⟨hloop, hch⟩, hbase⟩ := hchain
    refine ⟨⟨⟨(top4_iff σ' ta tb fc _).mpr ⟨?_, ?_⟩, ?_⟩, hch⟩, hbase⟩
    · intro h; rw [hfc']; simp only [eqs]; rw [hta', htb'] at h; simp [h]
    · intro h; rw [hr', hres, hta']; rw [hta', htb'] at h; rw [ite_neg' h]
    · rw [ltSignedResultLoop_eq]; exact hloop

/-! ## The `carry_out` encoding and the whole of `lt_or_le` -/

theorem Bool.eq_of_toNat_eq {x y : Bool} (h : x.toNat = y.toNat) : x = y := by
  cases x <;> cases y <;> simp_all

/-- The carry of `a + ~b + 1` is `a >= b`. -/
theorem carry_sub_ge (σ : Asg) (a b : Bv) (hl : a.length = b.length) :
    (toNat σ a + toNat σ (inverted b) + 1) / 2 ^ a.length = (decide (toNat σ b ≤ toNat σ a)).toNat := by
  have hi := toNat_inverted σ b
  have ha := toNat_lt σ a
  have hb := toNat_lt σ b
  rw [← hl] at hi hb
  have hp := two_pow_pos a.length
  by_cases h : toNat σ b ≤ toNat σ a
  · simp only [h, decide_true, Bool.toNat_true]
    have : toNat σ a + toNat σ (inverted b) + 1 = 2 ^ a.length + (toNat σ a - toNat σ b) := by omega
    rw [this, Nat.add_comm, Nat.add_div_right _ hp, Nat.div_eq_of_lt (by omega)]
  · simp only [h, decide_false, Bool.toNat_false]
    exact Nat.div_eq_of_lt (by omega)

theorem toNat_concat_le_iff (σ : Asg) {La Lb : Bv} {ta tb : Lit} (hl : La.length = Lb.length)
    (he : ta.eval σ = tb.eval σ) :
    toNat σ (Lb ++ [tb]) ≤ toNat σ (La ++ [ta]) ↔ toNat σ Lb ≤ toNat σ La := by
  rw [toNat_concat, toNat_concat, he, hl]; omega

theorem carryOut_sub_eval {s : P.St} {a b : Bv} (hl : a.length = b.length)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (carryOut P a (inverted b) (Lit.const true) s) (fun _ => True)
      (fun σ c => c.eval σ = decide (toNat σ b ≤ toNat σ a)) := by
  refine (carryOut_enc P _ _ (Lit.const true) s (by simp [hl]) ha (below_inverted hb)
    trivial).mono fun σ _ hc => ?_
  simp only [Lit.eval_const, Bool.toNat_true] at hc
  rw [carry_sub_ge σ _ _ hl] at hc
  exact Bool.eq_of_toNat_eq hc

theorem ltCarryStrict_enc {s : P.St} {La Lb : Bv} {ta tb : Lit} (rep : Rep)
    (hl : La.length = Lb.length)
    (ha : HasBelow.below (P.next s) (La ++ [ta])) (hb : HasBelow.below (P.next s) (Lb ++ [tb])) :
    Encodes P s (ltCarryStrict P (La ++ [ta]) (Lb ++ [tb]) rep s) (fun _ => True)
      (fun σ o => o.eval σ = cmpSpec false rep σ (La ++ [ta]) (Lb ++ [tb])) := by
  have hl' : (La ++ [ta]).length = (Lb ++ [tb]).length := by simp [hl]
  have hta : ta.Below (P.next s) := by
    rw [Bv.below_append] at ha; exact ha.2 ta (List.mem_singleton_self _)
  have htb : tb.Below (P.next s) := by
    rw [Bv.below_append] at hb; exact hb.2 tb (List.mem_singleton_self _)
  unfold ltCarryStrict
  refine Encodes.bind (carryOut_sub_eval P hl' ha hb) fun l1 b1 => ?_
  cases rep with
  | unsigned =>
    refine Encodes.pure (Lit.below_not.mpr b1) fun σ hc => ?_
    rw [Lit.eval_not, hc]
    simp only [cmpSpec, Bool.false_eq_true, ite_false]
    rcases Nat.lt_or_ge (toNat σ (La ++ [ta])) (toNat σ (Lb ++ [tb])) with h | h
    · simp [h, Nat.not_le.mpr h]
    · simp [h, Nat.not_lt.mpr h]
  | signed =>
    simp only [signBit_concat]
    refine Encodes.bind (P.lequal_enc (hta.mono l1) (htb.mono l1)) fun l2 b2 => ?_
    refine (P.lxor_enc b2 (b1.mono l2)).mono fun σ _ e2 e1 hc => ?_
    rw [e2, e1, hc, cmpSpec_signed false σ hl]
    by_cases he : ta.eval σ = tb.eval σ
    · rw [ite_pos' he]
      simp only [he, beq_self_eq_true, cmpSpec, Bool.false_eq_true, ite_false]
      simp only [toNat_concat_le_iff σ hl he]
      cases h : decide (toNat σ Lb ≤ toNat σ La) <;> simp_all
    · rw [ite_neg' he]
      have hne : (ta.eval σ == tb.eval σ) = false := by simpa using he
      rw [hne]
      have := toNat_lt σ La
      have hb' := toNat_lt σ Lb
      rw [← hl] at hb'
      rw [toNat_concat, toNat_concat, ← hl]
      revert he
      cases ta.eval σ <;> cases tb.eval σ <;> simp <;> omega

theorem cmpSpec_orEqual (rep : Rep) (σ : Asg) {a b : Bv} (hl : a.length = b.length) :
    cmpSpec true rep σ a b = (cmpSpec false rep σ a b || decide (toNat σ a = toNat σ b)) := by
  cases rep with
  | unsigned => simp [cmpSpec, Nat.le_iff_lt_or_eq]
  | signed =>
    have : toNat σ a = toNat σ b ↔ toInt σ a = toInt σ b := by
      constructor
      · intro h; rw [toNat_inj hl] at h; simp [toInt, h]
      · intro h
        have h1 := toInt_emod σ a
        have h2 := toInt_emod σ b
        rw [h, hl] at h1
        exact_mod_cast h1.symm.trans h2
    simp [cmpSpec, Int.le_iff_lt_or_eq, this]

/-- `lt_or_le` computes the comparison, for every representation and both
encodings. -/
theorem ltOrLe_enc {s : P.St} {a b : Bv} (orEqual : Bool) (rep : Rep)
    (hl : a.length = b.length) (hne : a ≠ [])
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (ltOrLe P orEqual a b rep s) (fun _ => True)
      (fun σ o => o.eval σ = cmpSpec orEqual rep σ a b) := by
  have hbne : b ≠ [] := by intro h; rw [h] at hl; exact hne (List.length_eq_zero_iff.mp hl)
  obtain ⟨La, ta, rfl⟩ := concat_of_ne_nil hne
  obtain ⟨Lb, tb, rfl⟩ := concat_of_ne_nil hbne
  have hLl : La.length = Lb.length := by simpa using hl
  have hta : ta.Below (P.next s) := by
    rw [Bv.below_append] at ha; exact ha.2 ta (List.mem_singleton_self _)
  have htb : tb.Below (P.next s) := by
    rw [Bv.below_append] at hb; exact hb.2 tb (List.mem_singleton_self _)
  by_cases hf : (P.hasSetTo && P.cnfWell) = true
  · unfold ltOrLe
    rw [ite_pos' hf]
    cases rep with
    | unsigned => exact ltOrLe_unsigned_compact P orEqual hl hne ha hb
    | signed =>
      simp only [signBit_concat]
      by_cases h1 : (ta.isFalse && tb.isTrue) = true
      · rw [ite_pos' h1]
        refine Encodes.pure trivial fun σ => ?_
        simp only [Bool.and_eq_true] at h1
        rw [cmpSpec_signed orEqual σ hLl, Lit.isFalse_eval h1.1, Lit.isTrue_eval h1.2]
        rfl
      · rw [ite_neg' h1]
        by_cases h2 : (ta.isTrue && tb.isFalse) = true
        · rw [ite_pos' h2]
          refine Encodes.pure trivial fun σ => ?_
          simp only [Bool.and_eq_true] at h2
          rw [cmpSpec_signed orEqual σ hLl, Lit.isTrue_eval h2.1, Lit.isFalse_eval h2.2]
          rfl
        · rw [ite_neg' h2]
          by_cases h3 : (La ++ [ta]).length = 1
          · rw [ite_pos' h3]
            have hLa : La = [] := by simpa using h3
            have hLb : Lb = [] := by rw [hLa] at hLl; simpa using hLl.symm
            subst hLa; subst hLb
            cases orEqual with
            | true =>
              refine (P.lor_enc hta (Lit.below_not.mpr htb)).mono fun σ _ e => ?_
              rw [e, Lit.eval_not, cmpSpec_signed true σ rfl]
              cases ta.eval σ <;> cases tb.eval σ <;> simp [cmpSpec]
            | false =>
              refine (P.land_enc hta (Lit.below_not.mpr htb)).mono fun σ _ e => ?_
              rw [e, Lit.eval_not, cmpSpec_signed false σ rfl]
              cases ta.eval σ <;> cases tb.eval σ <;> simp [cmpSpec]
          · rw [ite_neg' h3]
            have hLa : La ≠ [] := by intro h; apply h3; simp [h]
            exact ltSignedCompact_enc P orEqual hLl hLa ha hb
  · unfold ltOrLe
    rw [ite_neg' hf]
    cases orEqual with
    | false => exact ltCarryStrict_enc P rep hLl ha hb
    | true =>
      simp only [ite_true]
      refine Encodes.bind (ltCarryStrict_enc P rep hLl ha hb) fun l1 b1 => ?_
      refine Encodes.bind (equal_enc P hl (HasBelow.mono l1 ha) (HasBelow.mono l1 hb))
        fun l2 b2 => ?_
      refine (P.lor_enc (b1.mono l2) b2).mono fun σ _ e3 e2 e1 => ?_
      rw [e3, e2, e1, cmpSpec_orEqual rep σ hl]

/-- `rel` computes the relation its id names. -/
theorem rel_enc {s : P.St} {a b : Bv} (id : RelId) (rep : Rep)
    (hl : a.length = b.length) (hne : a ≠ [])
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (rel P a id b rep s) (fun _ => True)
      (fun σ o => o.eval σ = match id with
        | .equal => decide (toNat σ a = toNat σ b)
        | .notequal => !decide (toNat σ a = toNat σ b)
        | .le => cmpSpec true rep σ a b
        | .lt => cmpSpec false rep σ a b
        | .ge => cmpSpec true rep σ b a
        | .gt => cmpSpec false rep σ b a) := by
  have hbne : b ≠ [] := by intro h; rw [h] at hl; exact hne (List.length_eq_zero_iff.mp hl)
  cases id with
  | equal => exact equal_enc P hl ha hb
  | notequal =>
    have h := equal_enc P hl ha hb
    refine h.post (Lit.below_not.mpr h.below) fun σ _ e => ?_
    rw [Lit.eval_not, e]
  | le => exact ltOrLe_enc P true rep hl hne ha hb
  | lt => exact ltOrLe_enc P false rep hl hne ha hb
  | ge => exact ltOrLe_enc P true rep hl.symm hbne hb ha
  | gt => exact ltOrLe_enc P false rep hl.symm hbne hb ha

end Flattening
