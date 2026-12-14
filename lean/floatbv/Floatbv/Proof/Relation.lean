/-
Module: `relation`

`relation_enc`: `relation(src1, rel, src2)` is IEEE comparison of the
values: NaN is unordered, `+0 = -0`, `-inf < finite < +inf`.

The C++ compares the patterns as unsigned numbers ("this works due to the
BIAS"); `scaledMag_lt_iff` is that fact: below the sign bit, the unsigned
order of patterns is the order of their magnitudes, infinity included.
-/

import Floatbv.Proof.Fields

namespace Floatbv

open Flattening

variable (P : PropIface) (sp : FSpec)

/-! ## The order of magnitudes -/

theorem scaledMag_lt_pow (f E F : Nat) (hF : F < 2 ^ f) : scaledMag f E F < 2 ^ (f + E) := by
  unfold scaledMag
  split
  · next h => subst h; simpa using hF
  · next h =>
    have h1 : 2 ^ f + F < 2 ^ (f + 1) := by rw [Nat.pow_succ]; omega
    calc (2 ^ f + F) * 2 ^ (E - 1) < 2 ^ (f + 1) * 2 ^ (E - 1) :=
          Nat.mul_lt_mul_of_pos_right h1 (two_pow_pos _)
      _ = 2 ^ (f + E) := by rw [← Nat.pow_add]; congr 1; omega

theorem pow_le_scaledMag (f E F : Nat) (hE : E ≠ 0) : 2 ^ (f + E - 1) ≤ scaledMag f E F := by
  unfold scaledMag
  rw [ite_neg' hE]
  calc 2 ^ (f + E - 1) = 2 ^ f * 2 ^ (E - 1) := by rw [← Nat.pow_add]; congr 1; omega
    _ ≤ (2 ^ f + F) * 2 ^ (E - 1) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem scaledMag_strictMono {f E1 F1 E2 F2 : Nat} (h1 : F1 < 2 ^ f) (h2 : F2 < 2 ^ f)
    (hlt : F1 + 2 ^ f * E1 < F2 + 2 ^ f * E2) : scaledMag f E1 F1 < scaledMag f E2 F2 := by
  rcases Nat.lt_trichotomy E1 E2 with hE | hE | hE
  · have a := scaledMag_lt_pow f E1 F1 h1
    have b := pow_le_scaledMag f E2 F2 (by omega)
    have c : 2 ^ (f + E1) ≤ 2 ^ (f + E2 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · subst hE
    have hF : F1 < F2 := by omega
    unfold scaledMag
    split
    · exact hF
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (two_pow_pos _)
  · exfalso
    have : 2 ^ f * (E2 + 1) ≤ 2 ^ f * E1 := Nat.mul_le_mul_left _ hE
    rw [Nat.mul_succ] at this
    omega

theorem key_inj {f E1 F1 E2 F2 : Nat} (h1 : F1 < 2 ^ f) (h2 : F2 < 2 ^ f)
    (heq : F1 + 2 ^ f * E1 = F2 + 2 ^ f * E2) : E1 = E2 ∧ F1 = F2 := by
  have hp := two_pow_pos f
  have e1 : (F1 + 2 ^ f * E1) / 2 ^ f = E1 := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h1]; omega
  have e2 : (F2 + 2 ^ f * E2) / 2 ^ f = E2 := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h2]; omega
  have : E1 = E2 := by rw [← e1, ← e2, heq]
  subst this; exact ⟨rfl, by omega⟩

/-- Below the sign bit, the unsigned order of patterns is the order of
their magnitudes. -/
theorem scaledMag_lt_iff {f E1 F1 E2 F2 : Nat} (h1 : F1 < 2 ^ f) (h2 : F2 < 2 ^ f) :
    F1 + 2 ^ f * E1 < F2 + 2 ^ f * E2 ↔ scaledMag f E1 F1 < scaledMag f E2 F2 := by
  constructor
  · exact scaledMag_strictMono h1 h2
  · intro h
    rcases Nat.lt_trichotomy (F1 + 2 ^ f * E1) (F2 + 2 ^ f * E2) with h' | h' | h'
    · exact h'
    · obtain ⟨rfl, rfl⟩ := key_inj h1 h2 h'; omega
    · have := scaledMag_strictMono h2 h1 h'; omega

theorem scaledMag_eq_iff {f E1 F1 E2 F2 : Nat} (h1 : F1 < 2 ^ f) (h2 : F2 < 2 ^ f) :
    F1 + 2 ^ f * E1 = F2 + 2 ^ f * E2 ↔ scaledMag f E1 F1 = scaledMag f E2 F2 := by
  constructor
  · intro h; obtain ⟨rfl, rfl⟩ := key_inj h1 h2 h; rfl
  · intro h
    rcases Nat.lt_trichotomy (F1 + 2 ^ f * E1) (F2 + 2 ^ f * E2) with h' | h' | h'
    · have := scaledMag_strictMono h1 h2 h'; omega
    · exact h'
    · have := scaledMag_strictMono h2 h1 h'; omega

theorem beq_eq_decide (x y : Int) : (x == y) = decide (x = y) := by
  by_cases h : x = y <;> simp [h]

/-! ## IEEE comparison as a comparison of signed magnitudes -/

/-- The magnitude of a pattern that is not NaN, infinity included. -/
def patMag (bs : List Bool) : Nat := scaledMag sp.f (expField sp bs) (fracField sp bs)

/-- The signed magnitude of a pattern that is not NaN. -/
def patKey (bs : List Bool) : Int := FVal.signedMag (signField bs) (patMag sp bs)

theorem finite_lt_inf {E F : Nat} (hF : F < 2 ^ sp.f) (hE : E ≠ sp.maxExp) (hE' : E < 2 ^ sp.e) :
    scaledMag sp.f E F < scaledMag sp.f sp.maxExp 0 := by
  rw [← scaledMag_lt_iff hF (two_pow_pos _)]
  have : E + 1 ≤ sp.maxExp := by unfold FSpec.maxExp at *; omega
  have := Nat.mul_le_mul_left (2 ^ sp.f) this
  rw [Nat.mul_succ] at this
  omega

theorem inf_pos : 0 < scaledMag sp.f sp.maxExp 0 := by
  have := pow_le_scaledMag sp.f sp.maxExp 0 (Nat.ne_of_gt (maxExp_pos sp))
  have := two_pow_pos (sp.f + sp.maxExp - 1); omega

theorem decode_cmp (bs cs : List Bool) (hF1 : fracField sp bs < 2 ^ sp.f)
    (hF2 : fracField sp cs < 2 ^ sp.f) (hE1 : expField sp bs < 2 ^ sp.e)
    (hE2 : expField sp cs < 2 ^ sp.e)
    (hn1 : (decode sp bs).isNaN = false) (hn2 : (decode sp cs).isNaN = false) :
    FVal.flt (decode sp bs) (decode sp cs) = decide (patKey sp bs < patKey sp cs) ∧
    FVal.feq (decode sp bs) (decode sp cs) = decide (patKey sp bs = patKey sp cs) := by
  rw [decode_isNaN] at hn1 hn2
  unfold patKey patMag decode
  have hinf := inf_pos sp
  generalize expField sp bs = E1 at *
  generalize expField sp cs = E2 at *
  generalize fracField sp bs = F1 at *
  generalize fracField sp cs = F2 at *
  generalize signField bs = s1
  generalize signField cs = s2
  dsimp only
  by_cases h1 : E1 = sp.maxExp <;> by_cases h2 : E2 = sp.maxExp
  · have : F1 = 0 := by subst h1; simpa using hn1
    have : F2 = 0 := by subst h2; simpa using hn2
    subst h1 h2; simp only [ite_true, *]
    cases s1 <;> cases s2 <;> simp [FVal.flt, FVal.feq, FVal.signedMag] <;> omega
  · have : F1 = 0 := by subst h1; simpa using hn1
    have hlt := finite_lt_inf sp hF2 h2 hE2
    subst h1; simp only [ite_true, ite_false, *]
    cases s1 <;> cases s2 <;> simp [FVal.flt, FVal.feq, FVal.signedMag] <;> omega
  · have : F2 = 0 := by subst h2; simpa using hn2
    have hlt := finite_lt_inf sp hF1 h1 hE1
    subst h2; simp only [ite_true, ite_false, *]
    cases s1 <;> cases s2 <;> simp [FVal.flt, FVal.feq, FVal.signedMag] <;> omega
  · simp only [h1, h2, ite_false, FVal.flt, FVal.feq]
    exact ⟨trivial, beq_eq_decide _ _⟩

/-- The Boolean formula of `relation`, against signed magnitudes. -/
theorem rel_formula (W : Nat) (s1 s2 : Bool) (K1 K2 m1 m2 : Nat) (hK1 : K1 < W) (hK2 : K2 < W)
    (hlt : K1 < K2 ↔ m1 < m2) (hgt : K2 < K1 ↔ m2 < m1) (heq : K1 = K2 ↔ m1 = m2)
    (hz1 : K1 = 0 ↔ m1 = 0) (hz2 : K2 = 0 ↔ m2 = 0) :
    let lt1 := decide (K1 + W * s1.toNat < K2 + W * s2.toNat)
    let be := decide (K1 + W * s1.toNat = K2 + W * s2.toNat)
    let bz := decide (K1 = 0) && decide (K2 = 0)
    let lt3 := if xor s1 s2 = true then s1 else xor lt1 (s1 && s2)
    decide (FVal.signedMag s1 m1 < FVal.signedMag s2 m2) = (lt3 && !be && !bz) ∧
    decide (FVal.signedMag s1 m1 = FVal.signedMag s2 m2) = (be || bz) ∧
    (decide (FVal.signedMag s1 m1 < FVal.signedMag s2 m2) ||
      decide (FVal.signedMag s1 m1 = FVal.signedMag s2 m2)) = (lt3 || bz || be) := by
  intro lt1 be bz lt3
  have hz1' : (K1 = 0 ∧ m1 = 0) ∨ (K1 ≠ 0 ∧ m1 ≠ 0) := by
    by_cases h : K1 = 0
    · exact Or.inl ⟨h, hz1.mp h⟩
    · exact Or.inr ⟨h, fun h' => h (hz1.mpr h')⟩
  have hz2' : (K2 = 0 ∧ m2 = 0) ∨ (K2 ≠ 0 ∧ m2 ≠ 0) := by
    by_cases h : K2 = 0
    · exact Or.inl ⟨h, hz2.mp h⟩
    · exact Or.inr ⟨h, fun h' => h (hz2.mpr h')⟩
  have hord : (K1 < K2 ∧ m1 < m2) ∨ (K1 = K2 ∧ m1 = m2) ∨ (K2 < K1 ∧ m2 < m1) := by
    rcases Nat.lt_trichotomy K1 K2 with h | h | h
    · exact Or.inl ⟨h, hlt.mp h⟩
    · exact Or.inr (Or.inl ⟨h, heq.mp h⟩)
    · exact Or.inr (Or.inr ⟨h, hgt.mp h⟩)
  clear hlt hgt heq hz1 hz2
  cases s1 <;> cases s2 <;>
    simp only [lt1, be, bz, lt3, FVal.signedMag, Bool.toNat_false, Bool.toNat_true,
      Bool.false_eq_true, ite_true, ite_false, Bool.xor_false, Bool.xor_true, Bool.not_false,
      Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and,
      Nat.mul_zero, Nat.mul_one, Nat.add_zero] <;>
    refine ⟨?_, ?_, ?_⟩ <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff,
      Bool.false_eq_true, iff_false, false_or, true_or, iff_true, ite_false] <;>
    omega

/-! ## The circuit -/

theorem key_zero (f E F : Nat) : F + 2 ^ f * E = 0 ↔ E = 0 ∧ F = 0 := by
  rw [Nat.add_eq_zero_iff, Nat.mul_eq_zero]
  have := two_pow_pos f
  constructor
  · rintro ⟨h1, h2 | h2⟩ <;> omega
  · rintro ⟨h1, h2⟩; exact ⟨h2, Or.inr h1⟩

theorem toNat_split (σ : Asg) (src : Bv) (hw : WF sp src) :
    toNat σ src = toNat σ src.dropLast + 2 ^ (sp.f + sp.e) * (signField (bits σ src)).toNat := by
  obtain ⟨L, m, rfl⟩ := concat_of_ne_nil (WF.ne_nil sp hw)
  have hL : L.length = sp.f + sp.e := by unfold WF FSpec.width at hw; simp at hw; omega
  rw [toNat_concat, dropLast_concat', hL]
  simp [signField, msb]

theorem nan_cmp {x y : FVal} (h : (x.isNaN || y.isNaN) = true) :
    FVal.flt x y = false ∧ FVal.feq x y = false ∧ FVal.fle x y = false := by
  cases x <;> cases y <;> simp_all [FVal.isNaN, FVal.flt, FVal.feq, FVal.fle]

theorem lorL3_land {s : P.St} {x y z n : Lit} (hx : x.Below (P.next s))
    (hy : y.Below (P.next s)) (hz : z.Below (P.next s)) (hn : n.Below (P.next s)) :
    Encodes P s (P.land (P.lorL [x, y, z] s).1 n.not (P.lorL [x, y, z] s).2) (fun _ => True)
      (fun σ o => o.eval σ = ((x.eval σ || y.eval σ || z.eval σ) && !n.eval σ)) := by
  refine Encodes.bind (P.lorL_enc (l := [x, y, z]) (by simp [hx, hy, hz])) fun l1 b1 => ?_
  refine (P.land_enc b1 (Lit.below_not.mpr (hn.mono l1))).mono fun σ _ e2 e1 => ?_
  rw [e2, e1, Lit.eval_not]; simp [Bool.or_assoc]

theorem relationBase_enc {s : P.St} {a b : Bv} (r : Relt) (hr : r = .lt ∨ r = .le ∨ r = .eq)
    (ha : WF sp a) (hb : WF sp b)
    (hab : HasBelow.below (P.next s) a) (hbb : HasBelow.below (P.next s) b) :
    Encodes P s (relationBase P sp a r b s) (fun _ => True)
      (fun σ o => o.eval σ = relSpec r (decodeBv sp σ a) (decodeBv sp σ b)) := by
  have hl : a.length = b.length := by rw [ha, hb]
  unfold relationBase unsignedLessThan fIsZero
  refine Encodes.bind (isZero_enc P (below_dropLast hab)) fun l1 b1 => ?_
  refine Encodes.bind (isZero_enc P (below_dropLast (HasBelow.mono l1 hbb))) fun l2 b2 => ?_
  refine Encodes.bind (P.land_enc (b1.mono l2) b2) fun l3 b3 => ?_
  have l123 := Nat.le_trans l1 (Nat.le_trans l2 l3)
  refine Encodes.bind (fIsNaN_enc P sp ha (HasBelow.mono l123 hab)) fun l4 b4 => ?_
  refine Encodes.bind (fIsNaN_enc P sp hb (HasBelow.mono (Nat.le_trans l123 l4) hbb))
    fun l5 b5 => ?_
  refine Encodes.bind (P.lor_enc (b4.mono l5) b5) fun l6 b6 => ?_
  have L6 := Nat.le_trans l123 (Nat.le_trans l4 (Nat.le_trans l5 l6))
  have ha6 := HasBelow.mono L6 hab
  have hb6 := HasBelow.mono L6 hbb
  have hbz := b3.mono (Nat.le_trans l4 (Nat.le_trans l5 l6))
  -- the semantic facts every branch needs
  have key : ∀ σ, (decodeBv sp σ a).isNaN = false → (decodeBv sp σ b).isNaN = false →
      let K1 := toNat σ a.dropLast
      let K2 := toNat σ b.dropLast
      let s1 := signField (bits σ a)
      let s2 := signField (bits σ b)
      let W := 2 ^ (sp.f + sp.e)
      let lt1 := decide (K1 + W * s1.toNat < K2 + W * s2.toNat)
      let be := decide (K1 + W * s1.toNat = K2 + W * s2.toNat)
      let bz := decide (K1 = 0) && decide (K2 = 0)
      let lt3 := if xor s1 s2 = true then s1 else xor lt1 (s1 && s2)
      FVal.flt (decodeBv sp σ a) (decodeBv sp σ b) = (lt3 && !be && !bz) ∧
      FVal.feq (decodeBv sp σ a) (decodeBv sp σ b) = (be || bz) ∧
      FVal.fle (decodeBv sp σ a) (decodeBv sp σ b) = (lt3 || bz || be) := by
    intro σ hn1 hn2
    have hF1 := fracField_lt sp σ a ha
    have hF2 := fracField_lt sp σ b hb
    obtain ⟨c1, c2⟩ := decode_cmp sp _ _ hF1 hF2 (expField_lt sp σ a ha) (expField_lt sp σ b hb)
      hn1 hn2
    have hK1 := toNat_dropLast sp σ a ha
    have hK2 := toNat_dropLast sp σ b hb
    have hW1 : toNat σ a.dropLast < 2 ^ (sp.f + sp.e) := by
      have := toNat_lt σ a.dropLast
      rwa [List.length_dropLast, ha, show sp.width - 1 = sp.f + sp.e by unfold FSpec.width; omega] at this
    have hW2 : toNat σ b.dropLast < 2 ^ (sp.f + sp.e) := by
      have := toNat_lt σ b.dropLast
      rwa [List.length_dropLast, hb, show sp.width - 1 = sp.f + sp.e by unfold FSpec.width; omega] at this
    have f := rel_formula (2 ^ (sp.f + sp.e)) (signField (bits σ a)) (signField (bits σ b))
      (toNat σ a.dropLast) (toNat σ b.dropLast) (patMag sp (bits σ a)) (patMag sp (bits σ b))
      hW1 hW2 (by rw [hK1, hK2]; exact scaledMag_lt_iff hF1 hF2)
      (by rw [hK1, hK2]; exact scaledMag_lt_iff hF2 hF1)
      (by rw [hK1, hK2]; exact scaledMag_eq_iff hF1 hF2)
      (by rw [hK1, patMag, scaledMag_eq_zero, key_zero])
      (by rw [hK2, patMag, scaledMag_eq_zero, key_zero])
    obtain ⟨f1, f2, f3⟩ := f
    unfold decodeBv
    refine ⟨?_, ?_, ?_⟩
    · rw [c1]; exact f1
    · rw [c2]; exact f2
    · unfold FVal.fle; rw [c1, c2]; exact f3
  have hsa : (fSignBit a).Below _ := below_fSignBit ha6
  have hsb : (fSignBit b).Below _ := below_fSignBit hb6
  have hspl : ∀ σ, toNat σ a = toNat σ a.dropLast +
      2 ^ (sp.f + sp.e) * (signField (bits σ a)).toNat := fun σ => toNat_split sp σ a ha
  have hsplb : ∀ σ, toNat σ b = toNat σ b.dropLast +
      2 ^ (sp.f + sp.e) * (signField (bits σ b)).toNat := fun σ => toNat_split sp σ b hb
  have hsga : ∀ σ, (fSignBit a).eval σ = signField (bits σ a) :=
    fun σ => (signField_eq σ a (WF.ne_nil sp ha)).symm
  have hsgb : ∀ σ, (fSignBit b).eval σ = signField (bits σ b) :=
    fun σ => (signField_eq σ b (WF.ne_nil sp hb)).symm
  have hne : a ≠ [] := WF.ne_nil sp ha
  rcases hr with rfl | rfl | rfl
  · -- LT
    dsimp only
    rw [ite_pos' rfl]
    refine Encodes.bind (equal_enc P hl ha6 hb6) fun m1 c1 => ?_
    refine Encodes.bind (P.lxor_enc (hsa.mono m1) (hsb.mono m1)) fun m2 c2 => ?_
    refine Encodes.bind (ltOrLe_enc P false .unsigned hl hne (HasBelow.mono (by omega) ha6)
      (HasBelow.mono (by omega) hb6)) fun m3 c3 => ?_
    refine Encodes.bind (P.land_enc (hsa.mono (by omega)) (hsb.mono (by omega))) fun m4 c4 => ?_
    refine Encodes.bind (P.lxor_enc (c3.mono m4) c4) fun m5 c5 => ?_
    refine Encodes.bind (P.lselect_enc (c2.mono (by omega)) (hsa.mono (by omega)) c5)
      fun m6 c6 => ?_
    refine (P.landL_enc (l := [_, _, _, _]) ?_).mono ?_
    · simp only [HasBelow.list_cons, HasBelow.list_nil, and_true, HasBelow.lit_iff,
        Lit.below_not]
      exact ⟨c6, c1.mono (by omega), hbz.mono (by omega), b6.mono (by omega)⟩
    · intro σ _ eo e6 e5 e4 e3 e2 e1 r6 r5 r4 r3 r2 r1
      rw [eo]
      simp only [List.all_cons, List.all_nil, Bool.and_true, Lit.eval_not, e6, e5, e4, e3, e2,
        e1, r6, r5, r4, r3, r2, r1, hsga, hsgb, cmpSpec, Bool.false_eq_true, ite_false]
      simp only [relSpec]
      cases hn : ((decodeBv sp σ a).isNaN || (decodeBv sp σ b).isNaN)
      · simp only [Bool.or_eq_false_iff] at hn
        obtain ⟨k1, -, -⟩ := key σ hn.1 hn.2
        rw [k1, hspl σ, hsplb σ]
        simp only [Bool.not_false, Bool.and_true, Bool.and_assoc]
      · rw [(nan_cmp hn).1]
        simp only [Bool.or_eq_true] at hn
        rcases hn with h | h <;> simp
  · -- LE
    dsimp only
    rw [ite_neg' (by decide)]
    refine Encodes.bind (equal_enc P hl ha6 hb6) fun m1 c1 => ?_
    refine Encodes.bind (P.lxor_enc (hsa.mono m1) (hsb.mono m1)) fun m2 c2 => ?_
    refine Encodes.bind (ltOrLe_enc P false .unsigned hl hne (HasBelow.mono (by omega) ha6)
      (HasBelow.mono (by omega) hb6)) fun m3 c3 => ?_
    refine Encodes.bind (P.land_enc (hsa.mono (by omega)) (hsb.mono (by omega))) fun m4 c4 => ?_
    refine Encodes.bind (P.lxor_enc (c3.mono m4) c4) fun m5 c5 => ?_
    refine Encodes.bind (P.lselect_enc (c2.mono (by omega)) (hsa.mono (by omega)) c5)
      fun m6 c6 => ?_
    refine (lorL3_land P c6 (hbz.mono (by omega)) (c1.mono (by omega))
      (b6.mono (by omega))).mono ?_
    intro σ _ eo e6 e5 e4 e3 e2 e1 r6 r5 r4 r3 r2 r1
    rw [eo]
    simp only [e6, e5, e4, e3, e2,
      e1, r6, r5, r4, r3, r2, r1, hsga, hsgb, cmpSpec, Bool.false_eq_true, ite_false]
    simp only [relSpec]
    cases hn : ((decodeBv sp σ a).isNaN || (decodeBv sp σ b).isNaN)
    · simp only [Bool.or_eq_false_iff] at hn
      obtain ⟨-, -, k3⟩ := key σ hn.1 hn.2
      rw [k3, hspl σ, hsplb σ]
      simp only [Bool.not_false, Bool.and_true, Bool.or_assoc]
    · rw [(nan_cmp hn).2.2]
      simp only [Bool.or_eq_true] at hn
      rcases hn with h | h <;> simp
  · -- EQ
    dsimp only
    refine Encodes.bind (equal_enc P hl ha6 hb6) fun m1 c1 => ?_
    refine Encodes.bind (P.lor_enc c1 (hbz.mono m1)) fun m2 c2 => ?_
    refine (P.land_enc c2 (Lit.below_not.mpr (b6.mono (by omega)))).mono ?_
    intro σ _ eo e2 e1 r6 r5 r4 r3 r2 r1
    rw [eo, Lit.eval_not, e2, e1, r6, r5, r4, r3, r2, r1]
    simp only [relSpec]
    cases hn : ((decodeBv sp σ a).isNaN || (decodeBv sp σ b).isNaN)
    · simp only [Bool.or_eq_false_iff] at hn
      obtain ⟨-, k2, -⟩ := key σ hn.1 hn.2
      rw [k2, hspl σ, hsplb σ]
      simp only [Bool.not_false, Bool.and_true]
    · rw [(nan_cmp hn).2.1]
      simp only [Bool.or_eq_true] at hn
      rcases hn with h | h <;> simp

/-- `relation(src1, rel, src2)` is IEEE comparison of the values. -/
theorem relation_enc {s : P.St} {a b : Bv} (r : Relt) (ha : WF sp a) (hb : WF sp b)
    (hab : HasBelow.below (P.next s) a) (hbb : HasBelow.below (P.next s) b) :
    Encodes P s (relation P sp a r b s) (fun _ => True)
      (fun σ o => o.eval σ = relSpec r (decodeBv sp σ a) (decodeBv sp σ b)) := by
  cases r with
  | lt => exact relationBase_enc P sp .lt (Or.inl rfl) ha hb hab hbb
  | le => exact relationBase_enc P sp .le (Or.inr (Or.inl rfl)) ha hb hab hbb
  | eq => exact relationBase_enc P sp .eq (Or.inr (Or.inr rfl)) ha hb hab hbb
  | gt => exact relationBase_enc P sp .lt (Or.inl rfl) hb ha hbb hab
  | ge => exact relationBase_enc P sp .le (Or.inr (Or.inl rfl)) hb ha hbb hab

end Floatbv
