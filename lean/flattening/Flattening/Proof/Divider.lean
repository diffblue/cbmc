/-
Module: Dividers

`unsignedDivider_enc`: for a non-zero divisor, `unsigned_divider` yields
quotient and remainder; for a zero divisor it yields some unconstrained
values, and every model of the inputs extends.  `signedDivider_enc`: for a
non-zero divisor, `signed_divider` yields C's truncating quotient and
remainder, modulo `2^n`.
-/

import Flattening.Proof.NoOverflow
import Flattening.Impl.Divider

namespace Flattening

variable (P : PropIface)

/-! ## Constants -/

theorem toNat_const_eq_fromConstant {bv : Bv} (h : isConstant bv = true) (σ : Asg) :
    toNat σ bv = fromConstant bv := by
  unfold fromConstant toNat bits
  congr 1
  apply List.map_congr_left
  intro l hl
  have : l.isConst = true := by
    unfold isConstant at h; rw [List.all_eq_true] at h; exact h l hl
  exact Lit.isConst_eval_isTrue this σ

theorem toNat_buildConstant (σ : Asg) (k w : Nat) :
    toNat σ (buildConstant (k : Int) w) = k % 2 ^ w := by
  unfold buildConstant toNat bits
  rw [List.map_map]
  have : (Lit.eval σ ∘ Lit.const) = id := by funext b; rfl
  rw [this, List.map_id, val_natBits]
  have h : ((k : Int) % ((2 ^ w : Nat) : Int)).toNat = k % 2 ^ w := by
    rw [← Int.natCast_emod]; rfl
  rw [h, Nat.mod_mod]

theorem length_buildConstant (n : Int) (w : Nat) : (buildConstant n w).length = w := by
  simp [buildConstant, length_natBits]

theorem below_buildConstant (m : Nat) (n : Int) (w : Nat) :
    HasBelow.below m (buildConstant n w) := by
  intro l hl
  simp only [buildConstant, List.mem_map] at hl
  obtain ⟨b, _, rfl⟩ := hl
  trivial

/-! ## Assertions -/

/-- `prop.l_set_to_true(l)` for a literal `l` defined as `g` of the inputs:
the assertion assumes `g`. -/
theorem assert_enc {s : P.St} {r : Lit × P.St} {g : Asg → Bool}
    (E : Encodes P s r (fun _ => True) (fun σ o => o.eval σ = g σ))
    (hg : ∀ σ σ', Agree (P.next s) σ σ' → g σ = g σ') :
    Encodes P s ((), P.lsetTo r.1 true r.2) (fun σ => g σ = true) (fun _ _ => True) := by
  refine Encodes.bindQ E (Q₂ := fun σ => r.1.eval σ = true) ?_ (fun _ _ => trivial) ?_ ?_
    fun _ b1 => (P.lsetTo_enc true b1).mono fun _ _ _ _ _ => trivial
  · intro σ σ' hag h; rwa [← hg σ σ' hag]
  · intro σ _ e h; rw [← e]; exact h
  · intro σ h e; rw [e]; exact h

/-- `prop.l_set_to_true(prop.limplies(nz, l))` for a literal `l` defined as
`c` of the inputs: the assertion assumes `nz → c`. -/
theorem assertImp_enc {s : P.St} {r : Lit × P.St} {c : Asg → Bool} {nz : Lit}
    (E : Encodes P s r (fun _ => True) (fun σ o => o.eval σ = c σ))
    (hnz : nz.Below (P.next s)) (hc : ∀ σ σ', Agree (P.next s) σ σ' → c σ = c σ') :
    Encodes P s ((), P.lsetTo (P.limplies nz r.1 r.2).1 true (P.limplies nz r.1 r.2).2)
      (fun σ => nz.eval σ = true → c σ = true) (fun _ _ => True) := by
  have E' : Encodes P s (P.limplies nz r.1 r.2) (fun _ => True)
      (fun σ o => o.eval σ = (!nz.eval σ || c σ)) := by
    refine Encodes.bind E fun l1 b1 => ?_
    refine (P.limplies_enc (hnz.mono l1) b1).mono fun σ _ e2 e1 => ?_
    rw [e2, e1]
  refine (assert_enc P E' ?_).weaken ?_ ?_
  · intro σ σ' hag; rw [Lit.eval_agree hag hnz, hc σ σ' hag]
  · intro σ h; cases hn : nz.eval σ <;> simp_all
  · intro σ h _; refine ⟨?_, trivial⟩; cases hn : nz.eval σ <;> simp_all

/-! ## The unsigned divider -/

/-- What `dividerConstraints` assumes about `res = R` and `rem = M`. -/
def DivQ (σ : Asg) (a b R M : Bv) (nz : Lit) : Prop :=
  toNat σ R * toNat σ b < 2 ^ a.length ∧
  (toNat σ R * toNat σ b + toNat σ M < 2 ^ a.length ∧
  ((nz.eval σ = true → toNat σ R * toNat σ b + toNat σ M = toNat σ a) ∧
  ((nz.eval σ = true → toNat σ M < toNat σ b) ∧
  (nz.eval σ = true → toNat σ R ≤ toNat σ a))))

theorem dividerConstraints_enc {s : P.St} {a b R M : Bv} {nz : Lit} (hR : R.length = a.length)
    (hM : M.length = a.length) (hb : b.length = a.length) (hne : a ≠ [])
    (ha : HasBelow.below (P.next s) a) (hbb : HasBelow.below (P.next s) b)
    (hRb : HasBelow.below (P.next s) R) (hMb : HasBelow.below (P.next s) M)
    (hnz : nz.Below (P.next s)) :
    Encodes P s ((), dividerConstraints P a b R M nz s) (fun σ => DivQ σ a b R M nz)
      (fun _ _ => True) := by
  unfold dividerConstraints
  have hRne : R ≠ [] := by intro h; rw [h] at hR; exact hne (List.length_eq_zero_iff.mp hR.symm)
  have hMne : M ≠ [] := by intro h; rw [h] at hM; exact hne (List.length_eq_zero_iff.mp hM.symm)
  -- the product
  have e1 := unsignedMultiplierNoOverflow_enc P (hR.trans hb.symm) hRb hbb
  refine Encodes.bindQ e1 (Q₂ := fun σ =>
      toNat σ (unsignedMultiplierNoOverflow P R b s).1 + toNat σ M < 2 ^ a.length ∧
      ((nz.eval σ = true → toNat σ (unsignedMultiplierNoOverflow P R b s).1 + toNat σ M =
        toNat σ a) ∧
      ((nz.eval σ = true → toNat σ M < toNat σ b) ∧ (nz.eval σ = true → toNat σ R ≤ toNat σ a))))
    ?_ ?_ ?_ ?_ fun l1 b1 => ?_
  · intro σ σ' hag h
    simp only [DivQ] at h ⊢
    rw [← toNat_agree hag hRb, ← toNat_agree hag hbb, ← toNat_agree hag hMb,
      ← toNat_agree hag ha, ← Lit.eval_agree hag hnz]
    exact h
  · intro σ h; simpa [DivQ, hR] using h.1
  · intro σ h1 ⟨_, hv⟩ h; simp only [DivQ]; rw [hv] at h; rw [hR] at h1
    exact ⟨h1, h⟩
  · intro σ h ⟨_, hv⟩; rw [hv]; exact h.2
  · have hpl := unsignedMultiplierNoOverflow_length P R b s (hR.trans hb.symm)
    have e2 := adderNoOverflow_unsigned_enc P false (by rw [hpl, hR, hM]) b1
      (HasBelow.mono l1 hMb)
    refine Encodes.bindQ e2 (Q₂ := fun σ =>
        (nz.eval σ = true → toNat σ (adderNoOverflow P (unsignedMultiplierNoOverflow P R b s).1
          M false .unsigned (unsignedMultiplierNoOverflow P R b s).2).1 = toNat σ a) ∧
        ((nz.eval σ = true → toNat σ M < toNat σ b) ∧
          (nz.eval σ = true → toNat σ R ≤ toNat σ a))) ?_ ?_ ?_ ?_ fun l2 b2 => ?_
    · intro σ σ' hag h
      rw [← toNat_agree hag b1, ← toNat_agree hag (HasBelow.mono l1 hMb),
        ← toNat_agree hag (HasBelow.mono l1 hbb), ← toNat_agree hag (HasBelow.mono l1 ha),
        ← toNat_agree hag (HasBelow.mono l1 hRb), ← Lit.eval_agree hag (hnz.mono l1)]
      exact h
    · intro σ h; simpa [hpl, hR] using h.1
    · intro σ _ ⟨_, hv⟩ h
      refine ⟨?_, ?_, h.2⟩
      · have := toNat_lt σ (adderNoOverflow P (unsignedMultiplierNoOverflow P R b s).1
          M false .unsigned (unsignedMultiplierNoOverflow P R b s).2).1
        rw [adderNoOverflow_length P _ _ _ _ (by rw [hpl, hR, hM]), hpl, hR] at this
        simp at hv; omega
      · intro hz; have := h.1 hz; simp at hv; omega
    · intro σ h ⟨_, hv⟩
      refine ⟨fun hz => ?_, h.2.2⟩
      have := h.2.1 hz; simp at hv; omega
    · have hsl : (adderNoOverflow P (unsignedMultiplierNoOverflow P R b s).1 M false .unsigned
          (unsignedMultiplierNoOverflow P R b s).2).1.length = a.length := by
        rw [adderNoOverflow_length P _ _ _ _ (by rw [hpl, hR, hM]), hpl, hR]
      have l12 := Nat.le_trans l1 l2
      have G1 := assertImp_enc P (equal_enc P hsl b2 (HasBelow.mono l12 ha))
        (hnz.mono l12) (fun σ σ' hag => by
          rw [toNat_agree hag b2, toNat_agree hag (HasBelow.mono l12 ha)])
      refine Encodes.bindQ G1 (Q₂ := fun σ => (nz.eval σ = true → toNat σ M < toNat σ b) ∧
          (nz.eval σ = true → toNat σ R ≤ toNat σ a)) ?_ ?_ ?_ ?_ fun l3 _ => ?_
      · intro σ σ' hag h
        rw [← toNat_agree hag b2, ← toNat_agree hag (HasBelow.mono l12 ha),
          ← toNat_agree hag (HasBelow.mono l12 hMb), ← toNat_agree hag (HasBelow.mono l12 hbb),
          ← toNat_agree hag (HasBelow.mono l12 hRb), ← Lit.eval_agree hag (hnz.mono l12)]
        exact h
      · intro σ h hz; simpa using h.1 hz
      · intro σ h _ h2; exact ⟨fun hz => by simpa using h hz, h2⟩
      · intro σ h _; exact h.2
      · have l123 := Nat.le_trans l12 l3
        have G2 := assertImp_enc P (ltOrLe_enc P false .unsigned (hM.trans hb.symm) hMne
          (HasBelow.mono l123 hMb) (HasBelow.mono l123 hbb)) (hnz.mono l123)
          (fun σ σ' hag => by
            simp only [cmpSpec]
            rw [toNat_agree hag (HasBelow.mono l123 hMb), toNat_agree hag (HasBelow.mono l123 hbb)])
        refine Encodes.bindQ G2 (Q₂ := fun σ => nz.eval σ = true → toNat σ R ≤ toNat σ a)
          ?_ ?_ ?_ ?_ fun l4 _ => ?_
        · intro σ σ' hag h
          rw [← toNat_agree hag (HasBelow.mono l123 hMb), ← toNat_agree hag (HasBelow.mono l123 hbb),
            ← toNat_agree hag (HasBelow.mono l123 hRb), ← toNat_agree hag (HasBelow.mono l123 ha),
            ← Lit.eval_agree hag (hnz.mono l123)]
          exact h
        · intro σ h hz; simpa [cmpSpec] using h.1 hz
        · intro σ h _ h2; exact ⟨fun hz => by simpa [cmpSpec] using h hz, h2⟩
        · intro σ h _; exact h.2
        · have l1234 := Nat.le_trans l123 l4
          have G3 := assertImp_enc P (ltOrLe_enc P true .unsigned hR hRne
            (HasBelow.mono l1234 hRb) (HasBelow.mono l1234 ha)) (hnz.mono l1234)
            (fun σ σ' hag => by
              simp only [cmpSpec]
              rw [toNat_agree hag (HasBelow.mono l1234 hRb), toNat_agree hag (HasBelow.mono l1234 ha)])
          refine G3.weaken ?_ ?_
          · intro σ h hz; simpa [cmpSpec] using h hz
          · intro σ h _
            exact ⟨fun hz => by simpa [cmpSpec] using h hz, fun _ _ _ _ _ _ _ _ => trivial⟩

/-- `σ` with the block of variables `N .. N+n-1` set to the bits of `q`. -/
def Asg.setBlock (σ : Asg) (N n q : Nat) : Asg :=
  fun v => if N ≤ v ∧ v < N + n then (natBits n q).getD (v - N) false else σ v

theorem Asg.agree_setBlock (σ : Asg) (N n q : Nat) : Agree N σ (σ.setBlock N n q) := by
  intro v hv; simp [Asg.setBlock, Nat.not_le.mpr hv]

theorem toNat_setBlock (σ : Asg) (N n q : Nat) :
    toNat (σ.setBlock N n q) ((List.range n).map (fun i => Lit.var (N + i) false)) =
      q % 2 ^ n := by
  rw [← val_natBits]
  unfold toNat bits
  congr 1
  apply List.ext_getElem
  · simp [length_natBits]
  · intro i h1 h2
    simp only [List.map_map, List.getElem_map, List.getElem_range, Function.comp,
      Lit.eval_var_false, Asg.setBlock]
    simp only [List.length_map, List.length_range] at h1
    rw [ite_pos' ⟨Nat.le_add_right _ _, by omega⟩, Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl

theorem newVariables_local (k : Nat) (s : P.St) (h : P.Local s) :
    P.Local (newVariables P k s).2 := by
  intro σ σ' ha
  rw [newVariables_sat, newVariables_sat]
  exact h σ σ' (ha.mono (by rw [newVariables_next]; omega))

theorem toNat_any (σ : Asg) (b : Bv) : b.any (Lit.eval σ) = true ↔ toNat σ b ≠ 0 := by
  rw [Ne, toNat_eq_zero_iff]; simp

/-- What `unsigned_divider` computes. -/
def DivRel (σ : Asg) (a b : Bv) (r : Bv × Bv) : Prop :=
  r.1.length = a.length ∧ r.2.length = a.length ∧
    (toNat σ b ≠ 0 → toNat σ r.1 = toNat σ a / toNat σ b ∧ toNat σ r.2 = toNat σ a % toNat σ b)

theorem unsignedDivider_enc {s : P.St} {a b : Bv} (hl : a.length = b.length) (hne : a ≠ [])
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (unsignedDivider P a b s) (fun _ => True) (fun σ r => DivRel σ a b r) := by
  unfold unsignedDivider
  dsimp only
  split
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hca, hcb⟩, hnz⟩ := hc
    refine Encodes.pure ⟨below_buildConstant _ _ _, below_buildConstant _ _ _⟩ fun σ => ?_
    refine ⟨length_buildConstant _ _, length_buildConstant _ _, fun _ => ?_⟩
    rw [toNat_buildConstant, toNat_buildConstant, toNat_const_eq_fromConstant hca,
      toNat_const_eq_fromConstant hcb]
    have := toNat_lt σ a
    rw [toNat_const_eq_fromConstant hca] at this
    exact ⟨Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) this),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) this)⟩
  · -- names for the pieces
    have E0 := P.lorL_enc hb
    generalize hnz : P.lorL b s = nz at E0
    generalize hres : newVariables P a.length nz.2 = res
    generalize hrem : newVariables P a.length res.2 = rem
    have hresn : P.next res.2 = P.next nz.2 + a.length := by rw [← hres, newVariables_next]
    have hremn : P.next rem.2 = P.next nz.2 + a.length + a.length := by
      rw [← hrem, newVariables_next, hresn]
    have hres1 : res.1 = (List.range a.length).map (fun i => Lit.var (P.next nz.2 + i) false) := by
      rw [← hres, newVariables_fst]
    have hrem1 : rem.1 = (List.range a.length).map
        (fun i => Lit.var (P.next nz.2 + a.length + i) false) := by
      rw [← hrem, newVariables_fst, hresn]
    have hsres : ∀ σ, P.sat res.2 σ ↔ P.sat nz.2 σ := by intro σ; rw [← hres, newVariables_sat]
    have hsrem : ∀ σ, P.sat rem.2 σ ↔ P.sat res.2 σ := by intro σ; rw [← hrem, newVariables_sat]
    have l0 := E0.next_le
    have hRb : HasBelow.below (P.next rem.2) res.1 := by
      have h1 : HasBelow.below (P.next nz.2 + a.length) res.1 := by
        rw [← hres]; exact newVariables_below P _ _
      exact HasBelow.mono (by omega) h1
    have hMb : HasBelow.below (P.next rem.2) rem.1 := by
      have h1 := newVariables_below P a.length res.2
      rw [hrem] at h1
      exact HasBelow.mono (by omega) h1
    have hle : P.next s ≤ P.next rem.2 := by omega
    have hRl : res.1.length = a.length := by rw [hres1]; simp
    have hMl : rem.1.length = a.length := by rw [hrem1]; simp
    have Ec := dividerConstraints_enc P (s := rem.2) hRl hMl hl.symm hne (HasBelow.mono hle ha)
      (HasBelow.mono hle hb) hRb hMb (E0.below.mono (by omega))
    exact {
      next_le := Nat.le_trans hle Ec.next_le
      below := ⟨HasBelow.mono Ec.next_le hRb, HasBelow.mono Ec.next_le hMb⟩
      isLocal := by
        intro hl0
        apply Ec.isLocal
        rw [← hrem]; apply newVariables_local
        rw [← hres]; apply newVariables_local
        exact E0.isLocal hl0
      sound := by
        intro σ hσ
        obtain ⟨h1, hq, _⟩ := Ec.sound σ hσ
        rw [hsrem, hsres] at h1
        obtain ⟨h0, _, hnzv⟩ := E0.sound σ h1
        refine ⟨h0, trivial, hRl, hMl, fun hB => ?_⟩
        have hz : nz.1.eval σ = true := by rw [hnzv, toNat_any]; exact hB
        obtain ⟨_, _, hsum, hlt, _⟩ := hq
        have hsum := hsum hz
        have hlt := hlt hz
        have hpos : 0 < toNat σ b := Nat.pos_of_ne_zero hB
        obtain ⟨e1, e2⟩ := (Nat.div_mod_unique (a := toNat σ a) (d := toNat σ res.1)
          (c := toNat σ rem.1) hpos).mpr ⟨by rw [Nat.mul_comm, Nat.add_comm]; exact hsum, hlt⟩
        exact ⟨e1.symm, e2.symm⟩
      ext := by
        intro hl0 σ hσ _
        obtain ⟨σ0, hag0, hs0⟩ := E0.ext hl0 σ hσ trivial
        obtain ⟨_, _, hnzv⟩ := E0.sound σ0 hs0
        let N := P.next nz.2
        let A0 := toNat σ0 a
        let B0 := toNat σ0 b
        let q := if B0 = 0 then 0 else A0 / B0
        let m := if B0 = 0 then 0 else A0 % B0
        let σ1 := (σ0.setBlock N a.length q).setBlock (N + a.length) a.length m
        have hag1 : Agree N σ0 σ1 :=
          (Asg.agree_setBlock σ0 N a.length q).trans
            ((Asg.agree_setBlock _ (N + a.length) a.length m).mono (Nat.le_add_right _ _))
        have hs1 : P.sat rem.2 σ1 := by
          rw [hsrem, hsres]; exact (E0.isLocal hl0 σ0 σ1 hag1).mp hs0
        have hA : toNat σ1 a = A0 := (toNat_agree (hag1.mono l0) ha).symm
        have hB : toNat σ1 b = B0 := (toNat_agree (hag1.mono l0) hb).symm
        have hnz1 : nz.1.eval σ1 = nz.1.eval σ0 := (Lit.eval_agree hag1 E0.below).symm
        have hAlt : A0 < 2 ^ a.length := toNat_lt σ0 a
        have hq : toNat σ1 res.1 = q := by
          rw [hres1]
          have hag2 := Asg.agree_setBlock (σ0.setBlock N a.length q) (N + a.length) a.length m
          rw [← toNat_agree hag2 (by
            intro l hl
            simp only [List.mem_map, List.mem_range] at hl
            obtain ⟨i, hi, rfl⟩ := hl
            show N + i < N + a.length; omega)]
          rw [toNat_setBlock, Nat.mod_eq_of_lt]
          simp only [q]; split
          · exact two_pow_pos _
          · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hAlt
        have hm : toNat σ1 rem.1 = m := by
          rw [hrem1, toNat_setBlock, Nat.mod_eq_of_lt]
          simp only [m]; split
          · exact two_pow_pos _
          · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hAlt
        have hdq : DivQ σ1 a b res.1 rem.1 nz.1 := by
          simp only [DivQ, hq, hm, hA, hB, hnz1, hnzv, toNat_any]
          by_cases hB0 : B0 = 0
          · simp only [q, m, hB0, ite_true, Nat.zero_mul, Nat.zero_add]
            exact ⟨two_pow_pos _, two_pow_pos _, fun h => absurd hB0 h,
              fun h => absurd hB0 h, fun h => absurd hB0 h⟩
          · simp only [q, m, hB0, ite_false]
            have hdm := Nat.div_add_mod A0 B0
            refine ⟨?_, ?_, fun _ => ?_, fun _ => Nat.mod_lt _ (Nat.pos_of_ne_zero hB0),
              fun _ => Nat.div_le_self _ _⟩
            · have := Nat.div_mul_le_self A0 B0; omega
            · rw [Nat.mul_comm]; omega
            · rw [Nat.mul_comm]; omega
        obtain ⟨σ2, hag2, hs2⟩ := Ec.ext (by
          rw [← hrem]; apply newVariables_local
          rw [← hres]; apply newVariables_local
          exact E0.isLocal hl0) σ1 hs1 hdq
        exact ⟨σ2, hag0.trans ((hag1.mono l0).trans (hag2.mono hle)), hs2⟩ }

/-! ## The signed divider -/

/-- Selecting `-a` when the sign bit is set gives `|a|`. -/
theorem condNeg_abs (σ : Asg) (L : Bv) (m : Lit) {v : Nat}
    (hv : (v : Int) = (if m.eval σ then -(toNat σ (L ++ [m]) : Int) else toNat σ (L ++ [m])) %
      (2 : Int) ^ (L.length + 1)) :
    v = (toInt σ (L ++ [m])).natAbs ∧
      toInt σ (L ++ [m]) = if m.eval σ then -(v : Int) else v := by
  have hti : toInt σ (L ++ [m]) = (toNat σ L : Int) - if m.eval σ then (2 : Int) ^ L.length else 0 := by
    simp only [toInt, toNat, bits_append, bits_cons, bits_nil]
    rw [sval_concat]; simp
  have htn : (toNat σ (L ++ [m]) : Int) = toNat σ L + (2 : Int) ^ L.length * (m.eval σ).toNat := by
    rw [toNat_concat]; push_cast; rfl
  have hL : (toNat σ L : Int) < 2 ^ L.length := by exact_mod_cast toNat_lt σ L
  have hp : (2 : Int) ^ (L.length + 1) = 2 * 2 ^ L.length := by rw [Int.pow_succ]; omega
  have hpos : (0 : Int) < 2 ^ L.length := by exact_mod_cast two_pow_pos L.length
  rw [hti]
  cases hm : m.eval σ with
  | false =>
    simp only [hm, Bool.false_eq_true, ite_false, Int.sub_zero] at hv ⊢
    rw [htn, hm] at hv
    simp only [Bool.toNat_false] at hv
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hv
    constructor
    · omega
    · omega
  | true =>
    simp only [hm, ite_true] at hv ⊢
    rw [htn, hm] at hv
    simp only [Bool.toNat_true, Int.natCast_one, Int.mul_one] at hv
    have : -((toNat σ L : Int) + 2 ^ L.length) % 2 ^ (L.length + 1) =
        2 ^ L.length - toNat σ L := by
      rw [Int.emod_eq_add_self_emod, hp]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    rw [this] at hv
    constructor
    · omega
    · omega

/-- What `signed_divider` computes: C's truncating division, modulo `2^n`. -/
def SDivRel (σ : Asg) (a b : Bv) (r : Bv × Bv) : Prop :=
  r.1.length = a.length ∧ r.2.length = a.length ∧
    (toNat σ b ≠ 0 →
      (toNat σ r.1 : Int) = (toInt σ a).tdiv (toInt σ b) % (2 : Int) ^ a.length ∧
      (toNat σ r.2 : Int) = (toInt σ a).tmod (toInt σ b) % (2 : Int) ^ a.length)

/-- `select(c, negate(a), a)`, as a value. -/
theorem selNeg_val {σ : Asg} {a n r : Bv} {c : Lit} (hn : NegRel σ a n)
    (hr : bits σ r = if c.eval σ then bits σ n else bits σ a) :
    (toNat σ r : Int) = (if c.eval σ then -(toNat σ a : Int) else toNat σ a) %
      (2 : Int) ^ a.length := by
  rw [select_toNat hr]
  cases c.eval σ with
  | true => exact hn.2
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have := toNat_lt σ a
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast this)]

theorem tdiv_signs (U V : Nat) (sa sb : Bool) :
    ((if sa then -(U : Int) else U).tdiv (if sb then -(V : Int) else V)) =
      if xor sa sb then -((U / V : Nat) : Int) else ((U / V : Nat) : Int) := by
  cases sa <;> cases sb <;>
    simp [Int.neg_tdiv, Int.tdiv_neg]

theorem tmod_signs (U V : Nat) (sa sb : Bool) :
    ((if sa then -(U : Int) else U).tmod (if sb then -(V : Int) else V)) =
      if sa then -((U % V : Nat) : Int) else ((U % V : Nat) : Int) := by
  have h : (U : Int).tmod V = ((U % V : Nat) : Int) := (Int.ofNat_tmod U V).symm
  cases sa <;> cases sb <;> simp [Int.neg_tmod, Int.tmod_neg, h]

theorem toInt_ne_zero {σ : Asg} {b : Bv} (h : toNat σ b ≠ 0) : toInt σ b ≠ 0 := by
  intro h0
  have := toInt_emod σ b
  rw [h0, Int.zero_emod] at this
  exact h (by exact_mod_cast this.symm)

theorem signedDivider_enc {s : P.St} {a b : Bv} (hl : a.length = b.length)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (signedDivider P a b s) (fun _ => True) (fun σ r => SDivRel σ a b r) := by
  unfold signedDivider
  by_cases h0 : a = [] ∨ b = []
  · rw [ite_pos' h0]
    have : a = [] := by
      rcases h0 with h | h
      · exact h
      · rw [h] at hl; exact List.length_eq_zero_iff.mp hl
    subst this
    have : b = [] := List.length_eq_zero_iff.mp hl.symm
    subst this
    exact Encodes.pure ⟨Bv.below_nil _, Bv.below_nil _⟩ fun σ => ⟨rfl, rfl, fun h => absurd rfl h⟩
  · rw [ite_neg' h0]
    have hane : a ≠ [] := fun h => h0 (Or.inl h)
    have hbne : b ≠ [] := fun h => h0 (Or.inr h)
    obtain ⟨La, ma, rfl⟩ := concat_of_ne_nil hane
    obtain ⟨Lb, mb, rfl⟩ := concat_of_ne_nil hbne
    have hLl : La.length = Lb.length := by simpa using hl
    simp only [signBit_concat]
    have hma : ma.Below (P.next s) := by
      rw [Bv.below_append] at ha; exact ha.2 ma (List.mem_singleton_self _)
    have hmb : mb.Below (P.next s) := by
      rw [Bv.below_append] at hb; exact hb.2 mb (List.mem_singleton_self _)
    refine Encodes.bind (negate_enc P ha) fun l1 b1 => ?_
    refine Encodes.bind (negate_enc P (HasBelow.mono l1 hb)) fun l2 b2 => ?_
    refine Encodes.bind (select_enc P ma _ _ _ (negate_length ..) (hma.mono (by omega))
      (HasBelow.mono l2 b1) (HasBelow.mono (by omega) ha)) fun l3 b3 => ?_
    refine Encodes.bind (select_enc P mb _ _ _ (negate_length ..) (hmb.mono (by omega))
      (HasBelow.mono l3 b2) (HasBelow.mono (by omega) hb)) fun l4 b4 => ?_
    have hal : (select P ma (negate P (La ++ [ma]) s).1 (La ++ [ma])
        (negate P (Lb ++ [mb]) (negate P (La ++ [ma]) s).2).2).1.length = La.length + 1 := by
      rw [select_length P _ _ _ _ (negate_length ..), negate_length]; simp
    have hbl : (select P mb (negate P (Lb ++ [mb]) (negate P (La ++ [ma]) s).2).1 (Lb ++ [mb])
        (select P ma (negate P (La ++ [ma]) s).1 (La ++ [ma])
          (negate P (Lb ++ [mb]) (negate P (La ++ [ma]) s).2).2).2).1.length =
        La.length + 1 := by
      rw [select_length P _ _ _ _ (negate_length ..), negate_length]; simp [hLl]
    refine Encodes.bind (unsignedDivider_enc P (hal.trans hbl.symm)
      (by intro h; rw [h] at hal; simp at hal) (HasBelow.mono l4 b3) b4) fun l5 b5 => ?_
    refine Encodes.bind (negate_enc P b5.1) fun l6 b6 => ?_
    refine Encodes.bind (negate_enc P (HasBelow.mono l6 b5.2)) fun l7 b7 => ?_
    refine Encodes.bind (P.lxor_enc (hma.mono (by omega)) (hmb.mono (by omega)))
      fun l8 b8 => ?_
    refine Encodes.bind (select_enc P _ _ _ _ (negate_length ..) b8 (HasBelow.mono l8
      (HasBelow.mono l7 b6)) (HasBelow.mono (Nat.le_trans l6 (Nat.le_trans l7 l8)) b5.1))
      fun l9 b9 => ?_
    refine Encodes.bind (select_enc P ma _ _ _ (negate_length ..) (hma.mono (by omega))
      (HasBelow.mono (Nat.le_trans l8 l9) b7)
      (HasBelow.mono (Nat.le_trans l6 (Nat.le_trans l7 (Nat.le_trans l8 l9))) b5.2))
      fun l10 b10 => ?_
    refine Encodes.pure ⟨HasBelow.mono l10 b9, b10⟩ ?_
    intro σ ⟨hlr, hvr⟩ ⟨hlq, hvq⟩ e8 hnrem hnres ⟨hdl1, hdl2, hdv⟩ ⟨_, hsb⟩ ⟨_, hsa⟩ hn1 hn0
    have ha' := selNeg_val hn0 hsa
    have hb' := selNeg_val hn1 hsb
    simp only [List.length_append, List.length_singleton] at ha' hb'
    obtain ⟨hU, hX⟩ := condNeg_abs σ La ma ha'
    obtain ⟨hV, hY⟩ := condNeg_abs σ Lb mb hb'
    rw [negate_length, hdl1, hal] at hlq
    rw [negate_length, hdl2, hal] at hlr
    have hq := selNeg_val hnres hvq
    have hr := selNeg_val hnrem hvr
    rw [hdl1, hal, e8] at hq
    rw [hdl2, hal] at hr
    refine ⟨by simpa using hlq, by simpa using hlr, fun hB => ?_⟩
    have hV0 : toNat σ (select P mb (negate P (Lb ++ [mb]) (negate P (La ++ [ma]) s).2).1
        (Lb ++ [mb]) (select P ma (negate P (La ++ [ma]) s).1 (La ++ [ma])
          (negate P (Lb ++ [mb]) (negate P (La ++ [ma]) s).2).2).2).1 ≠ 0 := by
      rw [hV]; intro h; exact toInt_ne_zero hB (Int.natAbs_eq_zero.mp h)
    obtain ⟨hqv, hrv⟩ := hdv hV0
    simp only [List.length_append, List.length_singleton]
    rw [hX, hY, tdiv_signs, tmod_signs, ← hqv, ← hrv]
    exact ⟨hq, hr⟩

end Flattening
