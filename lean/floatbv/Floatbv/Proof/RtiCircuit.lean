/-
Module: `round_to_integral` computes `roundToIntegral`

The statements about the circuit of `round_to_integral`
(`Impl/RoundToIntegral.lean`), assembled from the vector loops
(`Proof/RtiVec.lean`), the constants (`Proof/BuildConst.lean`) and the
arithmetic (`Proof/RtiMath.lean`).
-/

import Floatbv.Proof.RtiVec
import Floatbv.Proof.BuildConst
import Floatbv.Proof.RtiMath

namespace Floatbv

open Flattening

variable (P : PropIface) (sp : FSpec) (mb : ModeBits)

theorem ModeBits.Below.mono' {mb : ModeBits} {n m : Nat} (h : n ≤ m) (hb : mb.Below n) :
    mb.Below m :=
  ⟨hb.1.mono h, hb.2.1.mono h, hb.2.2.1.mono h, hb.2.2.2.1.mono h, hb.2.2.2.2.mono h⟩

/-! ## Lengths -/

theorem length_shiftStages (k : ShiftKind) : ∀ (dist : List Lit) (j : Nat) (r : Bv) (s : P.St),
    (shiftStages P k dist j r s).1.length = r.length
  | [], _, r, _ => rfl
  | l :: ls, j, r, s => by
    simp only [shiftStages]
    by_cases hl : l ≠ Lit.const false
    · rw [ite_pos' hl, length_shiftStages k ls (j + 1)]
      rw [select_length P l (shiftConst r k (stageDistance j)) r s (by rw [length_shiftConst]),
        length_shiftConst]
    · rw [ite_neg' hl, length_shiftStages k ls (j + 1)]

theorem length_shiftBv (op : Bv) (k : ShiftKind) (dist : Bv) (s : P.St) :
    (shiftBv P op k dist s).1.length = op.length :=
  length_shiftStages P k dist 0 op s

theorem length_lowMaskLoop : ∀ (u : Bv) (s : P.St), (lowMaskLoop P u s).1.length = u.length
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, s => by
    simp only [lowMaskLoop, List.length_cons]
    have := length_lowMaskLoop (y :: rest) s
    simp only [List.length_cons] at this
    omega

theorem length_maskedLoop : ∀ (x l : Bv) (s : P.St), l.length = x.length →
    (maskedLoop P x l s).1.length = x.length
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, s, h => by
    simp only [maskedLoop, List.length_cons]
    rw [length_maskedLoop xs ys _ (by simpa using h)]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem addressBits_le_u (n : Nat) (hn : 1 ≤ n) : addressBits n ≤ n := by
  unfold addressBits
  by_cases h : n ≤ 2
  · rw [ite_pos' h]; omega
  · rw [ite_neg' h]
    have := Nat.log2_le_self (n - 1)
    omega

theorem expW_le_width (sp : FSpec) : max sp.e (addressBits sp.f) + 2 ≤ sp.width := by
  have h1 := addressBits_le_u sp.f sp.hf
  have := sp.he
  have := sp.hf
  unfold FSpec.width
  omega

/-! ## The distance of the shifter -/

theorem encDistFrom_replicate (σ : Asg) : ∀ (k j : Nat),
    encDistFrom σ (List.replicate k (Lit.const false)) j = 0
  | 0, _ => rfl
  | k + 1, j => by
    simp [List.replicate_succ, encDistFrom, encDistFrom_replicate σ k (j + 1)]

theorem encDistFrom_append_zeros (σ : Asg) : ∀ (xs : Bv) (k j : Nat),
    encDistFrom σ (xs ++ zeros k) j = encDistFrom σ xs j
  | [], k, j => by simp only [List.nil_append, zeros, encDistFrom]; exact encDistFrom_replicate σ k j
  | x :: xs, k, j => by
    simp only [List.cons_append, encDistFrom, encDistFrom_append_zeros σ xs k (j + 1)]

theorem zeroExt_eq (bv : Bv) (n : Nat) (h : bv.length ≤ n) :
    zeroExt bv n = bv ++ zeros (n - bv.length) := by
  unfold zeroExt extension zeros
  simp [List.take_of_length_le h]

/-! ## `round_up` -/

/-- What `round_up` computes, as a function of the literals. -/
def roundUpEval (σ : Asg) (sign lsb rbit sticky : Lit) : Bool :=
  if mb.even.eval σ then rbit.eval σ && (lsb.eval σ || sticky.eval σ)
  else if mb.away.eval σ then rbit.eval σ
  else if mb.plusInf.eval σ then !sign.eval σ && (rbit.eval σ || sticky.eval σ)
  else if mb.minusInf.eval σ then sign.eval σ && (rbit.eval σ || sticky.eval σ)
  else false

theorem roundUpLit_enc {s : P.St} (hmb : mb.Below (P.next s)) {sign lsb rbit sticky : Lit}
    (hsg : sign.Below (P.next s)) (hl : lsb.Below (P.next s)) (hr : rbit.Below (P.next s))
    (hst : sticky.Below (P.next s)) :
    Encodes P s (roundUpLit P mb sign lsb rbit sticky s) (fun _ => True)
      (fun σ o => o.eval σ = roundUpEval mb σ sign lsb rbit sticky) := by
  obtain ⟨hm1, hm2, hm3, hm4, hm5⟩ := hmb
  unfold roundUpLit
  refine Encodes.bind (P.lor_enc hl hst) fun l1 b1 => ?_
  refine Encodes.bind (P.land_enc (hr.mono l1) b1) fun l2 b2 => ?_
  refine Encodes.bind (P.lor_enc (hr.mono (Nat.le_trans l1 l2)) (hst.mono (Nat.le_trans l1 l2)))
    fun l3 b3 => ?_
  refine Encodes.bind (P.land_enc (Lit.below_not.mpr (hsg.mono (by omega))) b3) fun l4 b4 => ?_
  refine Encodes.bind (P.lor_enc (hr.mono (by omega)) (hst.mono (by omega))) fun l5 b5 => ?_
  refine Encodes.bind (P.land_enc (hsg.mono (by omega)) b5) fun l6 b6 => ?_
  refine Encodes.bind (P.lselect_enc (hm4.mono (by omega)) b6 (Lit.below_const _ false))
    fun l7 b7 => ?_
  refine Encodes.bind (P.lselect_enc (hm3.mono (by omega)) (b4.mono (by omega)) b7)
    fun l8 b8 => ?_
  refine Encodes.bind (P.lselect_enc (hm5.mono (by omega)) (hr.mono (by omega)) b8)
    fun l9 b9 => ?_
  refine (P.lselect_enc (hm1.mono (by omega)) (b2.mono (by omega)) b9).mono ?_
  intro σ _ e9 e8 e7 e6 e5 e4 e3 e2 e1 e0
  unfold roundUpEval
  rw [e9, e8, e7, e6, e5, e4, e3, e2, e1, e0]
  simp [Lit.eval_not]

/-! ## Identity cases -/

theorem roundIntegral_special (sp : FSpec) (rm : RM) (v : FVal)
    (h : (v.isZero || v.isNaN || v.isInf) = true) : roundIntegral sp rm v = v := by
  cases v with
  | nan => rfl
  | inf s => rfl
  | fin s N =>
    simp only [FVal.isZero, FVal.isNaN, FVal.isInf, Bool.or_false] at h
    cases N with
    | zero =>
      exact roundIntegral_of_integral sp rm s 0 (Nat.zero_mod _) (Nat.zero_le _)
    | succ n => simp at h

theorem roundIntegral_big (sp : FSpec) (rm : RM) (E F : Nat) (s : Bool) (hF : F < 2 ^ sp.f)
    (hE : E < sp.maxExp) (hex : (sp.f : Int) ≤ (if E = 0 then 1 else (E : Int)) - sp.bias) :
    roundIntegral sp rm (.fin s (scaledMag sp.f E F)) = .fin s (scaledMag sp.f E F) := by
  have hb1 := bias_pos sp
  have hf1 := sp.hf
  have hE0 : E ≠ 0 := by
    intro h; rw [h] at hex; simp at hex; omega
  have hEb : sp.f + sp.bias ≤ E := by
    rw [ite_neg' hE0] at hex; omega
  refine roundIntegral_of_integral sp rm s _ ?_ (scaledMag_le_maxN sp E F hF hE)
  unfold scaledMag
  rw [ite_neg' hE0]
  have : 2 ^ (E - 1) = 2 ^ sp.fracBits * 2 ^ (E - 1 - sp.fracBits) := by
    rw [← Nat.pow_add]; congr 1; unfold FSpec.fracBits; omega
  rw [this, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ sp.fracBits), Nat.mul_assoc]
  exact Nat.mul_mod_right _ _

theorem roundIntegral_decode_big (sp : FSpec) (rm : RM) (bs : List Bool)
    (hF : fracField sp bs < 2 ^ sp.f) (hE : expField sp bs < 2 ^ sp.e)
    (hex : (sp.f : Int) ≤ (if expField sp bs = 0 then 1 else (expField sp bs : Int)) - sp.bias) :
    roundIntegral sp rm (decode sp bs) = decode sp bs := by
  unfold decode
  dsimp only
  by_cases h : expField sp bs = sp.maxExp
  · rw [ite_pos' h]
    by_cases h2 : fracField sp bs = 0
    · rw [ite_pos' h2]; rfl
    · rw [ite_neg' h2]; rfl
  · rw [ite_neg' h]
    exact roundIntegral_big sp rm _ _ _ hF (by unfold FSpec.maxExp at *; omega) hex

theorem roundUpEval_denotes {σ : Asg} {rm : RM} (hdn : mb.Denotes σ rm) (sign lsb rbit sticky : Lit) :
    roundUpEval mb σ sign lsb rbit sticky =
      roundUpC rm (sign.eval σ) (lsb.eval σ) (rbit.eval σ) (sticky.eval σ) := by
  obtain ⟨h1, _, h3, h4, h5⟩ := hdn
  unfold roundUpEval roundUpC
  rw [h1, h3, h4, h5]
  cases rm <;> simp

theorem decode_nonspecial (sp : FSpec) (bs : List Bool)
    (h : ((decode sp bs).isZero || (decode sp bs).isNaN || (decode sp bs).isInf) = false) :
    expField sp bs ≠ sp.maxExp ∧ ¬(expField sp bs = 0 ∧ fracField sp bs = 0) ∧
      decode sp bs = .fin (signField bs) (scaledMag sp.f (expField sp bs) (fracField sp bs)) := by
  unfold decode at h ⊢
  dsimp only at h ⊢
  by_cases hE : expField sp bs = sp.maxExp
  · rw [ite_pos' hE] at h
    by_cases hF : fracField sp bs = 0 <;> simp [hF, FVal.isZero, FVal.isNaN, FVal.isInf] at h
  · rw [ite_neg' hE] at h ⊢
    refine ⟨hE, ?_, rfl⟩
    intro ⟨h1, h2⟩
    simp [FVal.isZero, FVal.isNaN, FVal.isInf, scaledMag, h1, h2] at h

theorem toNat_mag (σ : Asg) (L : Bv) : toNat σ (L ++ [Lit.const false]) = toNat σ L := by
  rw [toNat_append]; simp

theorem drop_value (σ : Asg) (dr exponent : Bv) (f expW D : Nat) (ex : Int)
    (hel : exponent.length = expW)
    (r1 : AddSubRel σ (buildConstant (f : Int) expW) exponent true dr)
    (hex : toInt σ exponent = ex) (hD : (D : Int) = f - ex) (hDlt : D < 2 ^ expW) :
    toNat σ dr = D := by
  obtain ⟨hl1, hv1⟩ := r1
  rw [length_buildConstant] at hv1
  simp only [ite_true] at hv1
  have hfn := toNat_buildConstant_int σ (f : Int) expW
  have hen := toInt_emod σ exponent
  rw [hel, hex] at hen
  rw [hfn, ← hen, ← Int.sub_eq_add_neg, ← Int.sub_emod, ← hD] at hv1
  have hM : ((2 ^ expW : Nat) : Int) = (2 : Int) ^ expW := by push_cast; rfl
  rw [Int.emod_eq_of_lt (by omega) (by rw [← hM]; exact_mod_cast hDlt)] at hv1
  exact_mod_cast hv1

theorem unit_value (σ : Asg) (dr un : Bv) (w expW D : Nat) (hdl : dr.length = expW)
    (hexpW : expW ≤ w) (hexpW64 : expW ≤ sizeTBits) (hDw : D < w) (hdn : toNat σ dr = D)
    (hw2 : 2 ≤ w)
    (r2 : un.length = (buildConstant (1 : Int) w).length ∧ toNat σ un =
      shiftVal .left (buildConstant (1 : Int) w).length (toNat σ (buildConstant (1 : Int) w))
        (encDistFrom σ (zeroExt dr w) 0)) :
    toNat σ un = 2 ^ D := by
  obtain ⟨_, hv⟩ := r2
  have h1 : toNat σ (buildConstant (1 : Int) w) = 1 % 2 ^ w := toNat_buildConstant_nat_u σ 1 w
  rw [zeroExt_eq dr w (by omega), encDistFrom_append_zeros, encDist_eq_toNat σ dr (by omega),
    hdn, h1, length_buildConstant] at hv
  rw [hv]
  have : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by
    have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega)
  simp only [shiftVal, this, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hDw)

theorem any_eval (σ : Asg) (xs : Bv) : xs.any (Lit.eval σ) = (bits σ xs).any id := by
  simp [bits, List.any_map, Function.comp_def]

theorem any_id_eq (bs : List Bool) : bs.any id = decide (val bs ≠ 0) := by
  have := val_eq_zero_iff bs
  by_cases h : bs.any id = true
  · rw [h]; simp; intro h0; rw [this] at h0; simp [h] at h0
  · have h' : bs.any id = false := by simpa using h
    rw [h']; simp; exact this.mpr h'

theorem tail_unitShape (D k : Nat) (h : 1 ≤ D) :
    (List.replicate D false ++ true :: List.replicate k false).tail =
      List.replicate (D - 1) false ++ true :: List.replicate k false := by
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  simp [List.replicate_succ]

theorem tail_maskShape (D k : Nat) (h : 1 ≤ D) :
    (List.replicate D true ++ List.replicate k false).tail =
      List.replicate (D - 1) true ++ List.replicate k false := by
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  simp [List.replicate_succ]

/-! ## The main part -/

/-- What the first part of `round_to_integral` establishes. -/
def MainHyps (σ : Asg) (src : Bv) (special expGeF : Lit) (exponent one half : Bv)
    (absLt1 : Lit) : Prop :=
  special.eval σ = ((decodeBv sp σ src).isZero || (decodeBv sp σ src).isNaN ||
    (decodeBv sp σ src).isInf) ∧
  toInt σ exponent = (if expField sp (bits σ src) = 0 then 1
    else (expField sp (bits σ src) : Int)) - sp.bias ∧
  expGeF.eval σ = decide ((sp.f : Int) ≤ toInt σ exponent) ∧
  toNat σ one = sp.bias * 2 ^ sp.f ∧
  toNat σ half = halfVal sp ∧
  absLt1.eval σ = decide (toNat σ src.dropLast < sp.bias * 2 ^ sp.f)

set_option hygiene false in
/-- `omega` without the relations of the circuit in the context. -/
macro "omg" : tactic =>
  `(tactic| (clear r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20; omega))

set_option maxHeartbeats 10000000 in
theorem roundToIntegralMain_enc {s : P.St} (rm : RM) (src : Bv) (special expGeF : Lit)
    (exponent one half : Bv) (absLt1 : Lit) (hw : WF sp src)
    (hbs : HasBelow.below (P.next s) src) (hsp : special.Below (P.next s))
    (hge : expGeF.Below (P.next s)) (hexp : HasBelow.below (P.next s) exponent)
    (hone : HasBelow.below (P.next s) one) (hhalf : HasBelow.below (P.next s) half)
    (habs : absLt1.Below (P.next s)) (hel : exponent.length = max sp.e (addressBits sp.f) + 2)
    (hol : one.length = sp.width) (hhl : half.length = sp.width)
    (hmb : mb.Below (P.next s)) (hd : max sp.e (addressBits sp.f) + 2 ≤ sizeTBits) :
    Encodes P s (roundToIntegralMain P sp mb src special expGeF exponent one half absLt1 s)
      (fun _ => True)
      (fun σ r => MainHyps sp σ src special expGeF exponent one half absLt1 → mb.Denotes σ rm →
        r.length = sp.width ∧ decodeBv sp σ r = roundIntegral sp rm (decodeBv sp σ src)) := by
  have hne := WF.ne_nil sp hw
  obtain ⟨L, m, rfl⟩ := concat_of_ne_nil hne
  have hLl : L.length = sp.f + sp.e := by unfold WF FSpec.width at hw; simp at hw; omega
  have hexW := expW_le_width sp
  have hf1 := sp.hf
  have he2 := sp.he
  have hmagl : (L ++ [Lit.const false]).length = sp.width := by
    simp [FSpec.width]; omega
  have hmagb : HasBelow.below (P.next s) (L ++ [Lit.const false]) :=
    Bv.below_append.mpr ⟨(Bv.below_append.mp hbs).1, Bv.below_cons.mpr ⟨trivial, Bv.below_nil _⟩⟩
  have hmagne : (L ++ [Lit.const false]) ≠ [] := by simp
  have hmm : HasBelow.below (P.next s) (List.replicate (sp.width - 1) (Lit.const true) ++
      [Lit.const false]) := by
    refine Bv.below_append.mpr ⟨?_, Bv.below_cons.mpr ⟨trivial, Bv.below_nil _⟩⟩
    intro l hl; rw [List.eq_of_mem_replicate hl]; trivial
  have hmml : (List.replicate (sp.width - 1) (Lit.const true) ++ [Lit.const false]).length =
      sp.width := by simp [FSpec.width]
  have hsgb : (fSignBit (L ++ [m])).Below (P.next s) := below_fSignBit hbs
  have hcb1 : HasBelow.below (P.next s) (buildConstant (1 : Int) sp.width) :=
    below_buildConstant _ _ _
  unfold roundToIntegralMain
  simp only [dropLast_concat']
  -- the exponent distance
  have hsub1 : ((buildConstant (sp.f : Int) (max sp.e (addressBits sp.f) + 2)).length =
      exponent.length) := by rw [length_buildConstant, hel]
  have hdr : Encodes P s (sub P (buildConstant (sp.f : Int) (max sp.e (addressBits sp.f) + 2))
      exponent s) (fun _ => True)
      (fun σ r => AddSubRel σ (buildConstant (sp.f : Int) (max sp.e (addressBits sp.f) + 2))
        exponent true r) :=
    addSub_enc P true hsub1 (below_buildConstant _ _ _) hexp
  have hdl : (sub P (buildConstant (sp.f : Int) (max sp.e (addressBits sp.f) + 2))
      exponent s).1.length = max sp.e (addressBits sp.f) + 2 := by
    unfold sub
    rw [addSub_length P _ _ true s hsub1, length_buildConstant]
  generalize sub P (buildConstant (sp.f : Int) (max sp.e (addressBits sp.f) + 2)) exponent s
    = dr at hdr hdl ⊢
  refine Encodes.bind hdr fun l1 b1 => ?_
  have hzl : (zeroExt dr.1 sp.width).length = sp.width := by
    unfold zeroExt; exact length_extension_u _ _ _ (by rw [hdl]; exact hexW)
  have hshift := shiftBv_enc P .left (Or.inl rfl) (HasBelow.mono l1 hcb1)
    (show HasBelow.below _ (zeroExt dr.1 sp.width) from below_extension_u b1 sp.width .unsigned)
  have hunl : (shiftBv P (buildConstant (1 : Int) sp.width) .left (zeroExt dr.1 sp.width)
      dr.2).1.length = sp.width := by rw [length_shiftBv, length_buildConstant]
  generalize shiftBv P (buildConstant (1 : Int) sp.width) .left (zeroExt dr.1 sp.width) dr.2
    = un at hshift hunl ⊢
  refine Encodes.bind hshift fun l2 b2 => ?_
  have hlm := lowMaskLoop_enc P un.1 un.2 b2
  have hlml : (lowMaskLoop P un.1 un.2).1.length = sp.width := by rw [length_lowMaskLoop, hunl]
  generalize lowMaskLoop P un.1 un.2 = lm at hlm hlml ⊢
  refine Encodes.bind hlm fun l3 b3 => ?_
  have hbl := bitsLoop_enc P (L ++ [m]) un.1 lm.1 lm.2
    (by rw [hunl]; simp [FSpec.width]; omega) (by rw [hlml]; simp [FSpec.width]; omega) hne
    (HasBelow.mono (by omega) hbs) (HasBelow.mono (by omega) b2) b3
  generalize bitsLoop P (L ++ [m]) un.1 lm.1 lm.2 = bl at hbl ⊢
  refine Encodes.bind hbl fun l4 b4 => ?_
  have hrl : Encodes P bl.2 (unsignedLessThan P (L ++ [Lit.const false]) half bl.2)
      (fun _ => True) (fun σ o => o.eval σ = cmpSpec false .unsigned σ (L ++ [Lit.const false])
        half) :=
    ltOrLe_enc P false .unsigned (hmagl.trans hhl.symm) hmagne
      (HasBelow.mono (by omega) hmagb) (HasBelow.mono (by omega) hhalf)
  generalize unsignedLessThan P (L ++ [Lit.const false]) half bl.2 = rl at hrl ⊢
  refine Encodes.bind hrl fun l5 b5 => ?_
  have hsl : Encodes P rl.2 (equal P (L ++ [Lit.const false]) half rl.2) (fun _ => True)
      (fun σ o => o.eval σ = decide (toNat σ (L ++ [Lit.const false]) = toNat σ half)) :=
    equal_enc P (hmagl.trans hhl.symm)
      (HasBelow.mono (by omega) hmagb) (HasBelow.mono (by omega) hhalf)
  generalize equal P (L ++ [Lit.const false]) half rl.2 = sl at hsl ⊢
  refine Encodes.bind hsl fun l6 b6 => ?_
  have hlmk := select_enc P absLt1 (List.replicate (sp.width - 1) (Lit.const true) ++
      [Lit.const false]) lm.1 sl.2 (hmml.trans hlml.symm)
    (Lit.Below.mono (by omega) habs) (HasBelow.mono (by omega) hmm) (HasBelow.mono (by omega) b3)
  have hlmkl : (select P absLt1 (List.replicate (sp.width - 1) (Lit.const true) ++
      [Lit.const false]) lm.1 sl.2).1.length = sp.width := by
    rw [select_length P _ _ _ _ (hmml.trans hlml.symm), hmml]
  generalize select P absLt1 (List.replicate (sp.width - 1) (Lit.const true) ++
      [Lit.const false]) lm.1 sl.2 = lk at hlmk hlmkl ⊢
  refine Encodes.bind hlmk fun l7 b7 => ?_
  have hun2 := select_enc P absLt1 one un.1 lk.2 (hol.trans hunl.symm)
    (Lit.Below.mono (by omega) habs) (HasBelow.mono (by omega) hone) (HasBelow.mono (by omega) b2)
  have hun2l : (select P absLt1 one un.1 lk.2).1.length = sp.width := by
    rw [select_length P _ _ _ _ (hol.trans hunl.symm), hol]
  generalize select P absLt1 one un.1 lk.2 = ut at hun2 hun2l ⊢
  refine Encodes.bind hun2 fun l8 b8 => ?_
  have hlo : Encodes P ut.2 (P.lorL bl.1.1 ut.2) (fun _ => True)
      (fun σ o => o.eval σ = bl.1.1.any (Lit.eval σ)) :=
    P.lorL_enc (HasBelow.mono (by omega) b4.1)
  generalize P.lorL bl.1.1 ut.2 = lo at hlo ⊢
  refine Encodes.bind hlo fun l9 b9 => ?_
  have hlsb : Encodes P lo.2 (P.land absLt1.not lo.1 lo.2) (fun _ => True)
      (fun σ o => o.eval σ = (absLt1.not.eval σ && lo.1.eval σ)) :=
    P.land_enc (Lit.below_not.mpr (Lit.Below.mono (by omega) habs)) b9
  generalize P.land absLt1.not lo.1 lo.2 = lsb at hlsb ⊢
  refine Encodes.bind hlsb fun l10 b10 => ?_
  have hro : Encodes P lsb.2 (P.lorL bl.1.2.1 lsb.2) (fun _ => True)
      (fun σ o => o.eval σ = bl.1.2.1.any (Lit.eval σ)) :=
    P.lorL_enc (HasBelow.mono (by omega) b4.2.1)
  generalize P.lorL bl.1.2.1 lsb.2 = ro at hro ⊢
  refine Encodes.bind hro fun l11 b11 => ?_
  have hrbit : Encodes P ro.2 (P.lselect absLt1 rl.1.not ro.1 ro.2) (fun _ => True)
      (fun σ o => o.eval σ = if absLt1.eval σ then (rl.1.not).eval σ else ro.1.eval σ) :=
    P.lselect_enc (Lit.Below.mono (by omega) habs)
      (Lit.below_not.mpr (Lit.Below.mono (by omega) b5)) b11
  generalize P.lselect absLt1 rl.1.not ro.1 ro.2 = rbit at hrbit ⊢
  refine Encodes.bind hrbit fun l12 b12 => ?_
  have hso : Encodes P rbit.2 (P.lorL bl.1.2.2 rbit.2) (fun _ => True)
      (fun σ o => o.eval σ = bl.1.2.2.any (Lit.eval σ)) :=
    P.lorL_enc (HasBelow.mono (by omega) b4.2.2)
  generalize P.lorL bl.1.2.2 rbit.2 = so at hso ⊢
  refine Encodes.bind hso fun l13 b13 => ?_
  have hsticky : Encodes P so.2 (P.lselect absLt1 sl.1.not so.1 so.2) (fun _ => True)
      (fun σ o => o.eval σ = if absLt1.eval σ then (sl.1.not).eval σ else so.1.eval σ) :=
    P.lselect_enc (Lit.Below.mono (by omega) habs)
      (Lit.below_not.mpr (Lit.Below.mono (by omega) b6)) b13
  generalize P.lselect absLt1 sl.1.not so.1 so.2 = sticky at hsticky ⊢
  refine Encodes.bind hsticky fun l14 b14 => ?_
  have hinc : Encodes P sticky.2 (roundUpLit P mb (fSignBit (L ++ [m])) lsb.1 rbit.1 sticky.1
      sticky.2) (fun _ => True)
      (fun σ o => o.eval σ = roundUpEval mb σ (fSignBit (L ++ [m])) lsb.1 rbit.1 sticky.1) :=
    roundUpLit_enc P mb (ModeBits.Below.mono' (by omega) hmb) (Lit.Below.mono (by omega) hsgb)
      (Lit.Below.mono (by omega) b10) (Lit.Below.mono (by omega) b12) b14
  generalize roundUpLit P mb (fSignBit (L ++ [m])) lsb.1 rbit.1 sticky.1 sticky.2 = inc at hinc ⊢
  refine Encodes.bind hinc fun l15 b15 => ?_
  have hsrcl : (L ++ [m]).length = sp.width := hw
  have hmk := maskedLoop_enc P (L ++ [m]) lk.1 inc.2 (hlmkl.trans hsrcl.symm)
    (HasBelow.mono (by omega) hbs) (HasBelow.mono (by omega) b7)
  have hmkl : (maskedLoop P (L ++ [m]) lk.1 inc.2).1.length = sp.width := by
    rw [length_maskedLoop P _ _ _ (hlmkl.trans hsrcl.symm), hsrcl]
  generalize maskedLoop P (L ++ [m]) lk.1 inc.2 = mk at hmk hmkl ⊢
  refine Encodes.bind hmk fun l16 b16 => ?_
  have hsum : Encodes P mk.2 (add P mk.1 ut.1 mk.2) (fun _ => True)
      (fun σ r => AddSubRel σ mk.1 ut.1 false r) :=
    addSub_enc P false (hmkl.trans hun2l.symm) b16 (HasBelow.mono (by omega) b8)
  have hsuml : (add P mk.1 ut.1 mk.2).1.length = sp.width := by
    unfold add; rw [addSub_length P _ _ false _ (hmkl.trans hun2l.symm), hmkl]
  generalize add P mk.1 ut.1 mk.2 = sm at hsum hsuml ⊢
  refine Encodes.bind hsum fun l17 b17 => ?_
  have hres := select_enc P inc.1 sm.1 mk.1 sm.2 (hsuml.trans hmkl.symm)
    (Lit.Below.mono (by omega) b15) b17 (HasBelow.mono (by omega) b16)
  have hresl : (select P inc.1 sm.1 mk.1 sm.2).1.length = sp.width := by
    rw [select_length P _ _ _ _ (hsuml.trans hmkl.symm), hsuml]
  generalize select P inc.1 sm.1 mk.1 sm.2 = rs at hres hresl ⊢
  refine Encodes.bind hres fun l18 b18 => ?_
  have hout : Encodes P rs.2 (P.lor special expGeF rs.2) (fun _ => True)
      (fun σ o => o.eval σ = (special.eval σ || expGeF.eval σ)) :=
    P.lor_enc (hsp.mono (by omega)) (hge.mono (by omega))
  generalize P.lor special expGeF rs.2 = ou at hout ⊢
  refine Encodes.bind hout fun l19 b19 => ?_
  refine (select_enc P ou.1 (L ++ [m]) rs.1 ou.2 (hsrcl.trans hresl.symm) b19
    (HasBelow.mono (by omega) hbs) (HasBelow.mono (by omega) b18)).mono ?_
  intro σ _ r20 r19 r18 r17 r16 r15 r14 r13 r12 r11 r10 r9 r8 r7 r6 r5 r4 r3 r2 r1 hh hdn
  obtain ⟨hsp_v, hexp_v, hge_v, hone_v, hhalf_v, habs_v⟩ := hh
  generalize select P ou.1 (L ++ [m]) rs.1 ou.2 = fin at r20 ⊢
  have hsrcl : (L ++ [m]).length = sp.width := hw
  refine ⟨r20.1.trans hsrcl, ?_⟩
  by_cases hou : ou.1.eval σ = true
  · rw [ite_pos' hou] at r20
    have hdec : decodeBv sp σ fin.1 = decodeBv sp σ (L ++ [m]) := by
      unfold decodeBv; rw [r20.2]
    rw [hdec]
    rw [r19] at hou
    simp only [Bool.or_eq_true] at hou
    rcases hou with h | h
    · rw [hsp_v] at h
      exact (roundIntegral_special sp rm _ h).symm
    · rw [hge_v] at h
      simp only [decide_eq_true_eq] at h
      rw [hexp_v] at h
      exact (roundIntegral_decode_big sp rm _ (fracField_lt sp σ _ hw) (expField_lt sp σ _ hw)
        h).symm
  · rw [ite_neg' hou] at r20
    have hdec : decodeBv sp σ fin.1 = decodeBv sp σ rs.1 := by
      unfold decodeBv; rw [r20.2]
    rw [hdec]
    rw [r19] at hou
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hou
    obtain ⟨hspf, hgef⟩ := hou
    rw [hsp_v] at hspf
    obtain ⟨hEmax, hnz, hdv⟩ := decode_nonspecial sp (bits σ (L ++ [m])) hspf
    have hex_lt : ¬ (sp.f : Int) ≤ toInt σ exponent := by
      intro h; rw [hge_v] at hgef; simp [h] at hgef
    rw [hexp_v] at hex_lt
    have hsgn := signField_eq σ (L ++ [m]) hne
    simp only [fSignBit, signBit_concat] at hsgn
    have hpv := toNat_dropLast sp σ (L ++ [m]) hw
    rw [dropLast_concat'] at hpv
    have hEl := expField_lt sp σ (L ++ [m]) hw
    have hFl := fracField_lt sp σ (L ++ [m]) hw
    have hsrcl : (L ++ [m]).length = sp.width := hw
    have hresl' : (bits σ rs.1).length = sp.width := by rw [length_bits, hresl]
    unfold decodeBv
    unfold decodeBv at *
    rw [hdv]
    rw [hsgn] at hdv
    generalize expField sp (bits σ (L ++ [m])) = E at *
    generalize fracField sp (bits σ (L ++ [m])) = F at *
    rw [hsgn]
    by_cases a1 : absLt1.eval σ = true
    · -- the magnitude is below one
      have hlt1 : E * 2 ^ sp.f + F < sp.bias * 2 ^ sp.f := by
        rw [habs_v, dropLast_concat', hpv] at a1
        simp only [decide_eq_true_eq] at a1
        have hc : E * 2 ^ sp.f = 2 ^ sp.f * E := Nat.mul_comm _ _
        omega
      have hEb : E < sp.bias := by
        by_cases h : E < sp.bias
        · exact h
        · exfalso
          have : sp.bias * 2 ^ sp.f ≤ E * 2 ^ sp.f := Nat.mul_le_mul_right _ (by omega)
          omega
      have hpow := two_pow_pos sp.f
      -- the vectors
      have hlk : bits σ lk.1 = List.replicate (sp.width - 1) true ++ [false] := by
        rw [r7.2, ite_pos' a1]; simp [bits, List.map_replicate]
      have hmkb : bits σ mk.1 = List.replicate (sp.f + sp.e) false ++
          (bits σ (L ++ [m])).drop (sp.f + sp.e) := by
        rw [r16.2, hlk]
        have : sp.width - 1 = sp.f + sp.e := by unfold FSpec.width; omega
        rw [this]
        exact zipWith_mask (sp.f + sp.e) 1 _ (by simp [hLl])
      have hsrcn : toNat σ (L ++ [m]) = toNat σ L + 2 ^ (sp.f + sp.e) * (m.eval σ).toNat := by
        rw [toNat_concat, hLl]
      have hLlt : toNat σ L < 2 ^ (sp.f + sp.e) := by
        have := toNat_lt σ L; rwa [hLl] at this
      have hmkn : toNat σ mk.1 = (m.eval σ).toNat * 2 ^ (sp.f + sp.e) := by
        unfold toNat
        rw [hmkb, val_mask_clear]
        have : val (bits σ (L ++ [m])) = toNat σ (L ++ [m]) := rfl
        rw [this, hsrcn, Nat.add_comm, Nat.mul_add_div (two_pow_pos _),
          Nat.div_eq_of_lt hLlt, Nat.add_zero]
      have hut : toNat σ ut.1 = sp.bias * 2 ^ sp.f := by
        have h8 := r8.2
        rw [ite_pos' a1] at h8
        show val (bits σ ut.1) = _
        rw [h8]; exact hone_v
      have hpv' : toNat σ L = E * 2 ^ sp.f + F := by rw [hpv, Nat.mul_comm]; omega
      have hlsb : lsb.1.eval σ = false := by
        rw [r10]; simp [Lit.eval_not, a1]
      have hrbit : rbit.1.eval σ = decide (¬ E * 2 ^ sp.f + F < halfVal sp) := by
        rw [r12, ite_pos' a1, Lit.eval_not, r5, cmpSpec, toNat_mag, hhalf_v, hpv']
        by_cases h : E * 2 ^ sp.f + F < halfVal sp <;> simp [h] <;> omega
      have hstick : sticky.1.eval σ = decide (¬ E * 2 ^ sp.f + F = halfVal sp) := by
        rw [r14, ite_pos' a1, Lit.eval_not, r6, toNat_mag, hhalf_v, hpv']
        simp
      have hinc : inc.1.eval σ = roundUpC rm (m.eval σ) false (rbit.1.eval σ)
          (sticky.1.eval σ) := by
        rw [r15, roundUpEval_denotes mb hdn, hlsb]
        simp [fSignBit, signBit_concat]
      obtain ⟨hpl, heq⟩ := rti_case_lt1 sp rm (m.eval σ) E F hFl hEb hnz (inc.1.eval σ)
        (rbit.1.eval σ) (sticky.1.eval σ) hrbit hstick hinc
      have hmx : sp.maxExp * 2 ^ sp.f < 2 ^ (sp.f + sp.e) := by
        have hm : sp.maxExp < 2 ^ sp.e := by unfold FSpec.maxExp; have := two_pow_pos sp.e; omega
        rw [Nat.pow_add, Nat.mul_comm (2 ^ sp.f)]
        exact Nat.mul_lt_mul_of_pos_right hm (two_pow_pos _)
      have hr18 := select_toNat r18.2
      have hsm : toNat σ sm.1 = (toNat σ mk.1 + toNat σ ut.1) % 2 ^ sp.width := by
        obtain ⟨hl17, hv17⟩ := r17
        simp only [Bool.false_eq_true, ite_false, hmkl] at hv17
        have : ((toNat σ sm.1 : Nat) : Int) =
            (((toNat σ mk.1 + toNat σ ut.1) % 2 ^ sp.width : Nat) : Int) := by
          push_cast; exact hv17
        exact_mod_cast this
      have hrsn : toNat σ rs.1 = (m.eval σ).toNat * 2 ^ (sp.f + sp.e) +
          (inc.1.eval σ).toNat * (sp.bias * 2 ^ sp.f) := by
        rw [hr18]
        cases hi : inc.1.eval σ
        · simp [hmkn]
        · simp only [ite_true, hsm, hmkn, hut, Bool.toNat_true, Nat.one_mul]
          rw [hi] at hpl
          simp only [Bool.toNat_true, Nat.one_mul] at hpl
          have hw2 : 2 ^ sp.width = 2 * 2 ^ (sp.f + sp.e) := by
            unfold FSpec.width; rw [Nat.pow_succ]; omega
          have hsg := Bool.toNat_le_one (m.eval σ)
          apply Nat.mod_eq_of_lt
          rw [hw2]
          have : (m.eval σ).toNat * 2 ^ (sp.f + sp.e) ≤ 2 ^ (sp.f + sp.e) := by
            cases m.eval σ <;> simp
          omega
      rw [decode_of_val sp (bits σ rs.1) (m.eval σ) _ hresl' (by
        show toNat σ rs.1 = _; rw [hrsn]) hpl]
      exact heq
    · -- the magnitude is at least one
      have hpow := two_pow_pos sp.f
      have hb1 := bias_pos sp
      have hge1 : ¬ E * 2 ^ sp.f + F < sp.bias * 2 ^ sp.f := by
        rw [habs_v, dropLast_concat', hpv] at a1
        simp only [decide_eq_true_eq] at a1
        have hc : E * 2 ^ sp.f = 2 ^ sp.f * E := Nat.mul_comm _ _
        omg
      have hEb : sp.bias ≤ E := by
        by_cases h : sp.bias ≤ E
        · exact h
        · exfalso
          have : (E + 1) * 2 ^ sp.f ≤ sp.bias * 2 ^ sp.f := Nat.mul_le_mul_right _ (by omg)
          rw [Nat.add_mul] at this
          omg
      have hE0 : E ≠ 0 := by omg
      have hEf : E < sp.f + sp.bias := by
        rw [ite_neg' hE0] at hex_lt; omg
      obtain ⟨D, hD⟩ : ∃ D, D = sp.f + sp.bias - E := ⟨_, rfl⟩
      have hD1 : 1 ≤ D := by omg
      have hDf : D ≤ sp.f := by omg
      have hDE : D + (E - 1) = sp.fracBits := by unfold FSpec.fracBits; omg
      have hmaxlt := bias_lt_maxExp sp
      have hEm : E < sp.maxExp := by
        have := hEl; unfold FSpec.maxExp at *; omg
      have hodd : D = sp.f → (E - 1) % 2 = 0 := by
        intro h
        have : E = sp.bias := by omg
        have := bias_odd sp
        omg
      have hDw : D < sp.width := by unfold FSpec.width; omg
      have hf2 : sp.f < 2 ^ (max sp.e (addressBits sp.f) + 2) := by
        have h1 := le_two_pow_addressBits sp.f
        have h2 : 2 ^ (addressBits sp.f + 2) ≤ 2 ^ (max sp.e (addressBits sp.f) + 2) :=
          Nat.pow_le_pow_right (by decide) (by omg)
        have h3 : 2 ^ (addressBits sp.f + 2) = 4 * 2 ^ addressBits sp.f := by
          rw [Nat.pow_add]; omg
        omg
      -- the shift distance and the unit
      have hdrn : toNat σ dr.1 = D := by
        refine drop_value σ dr.1 exponent sp.f _ D ((E : Int) - sp.bias) hel r1 ?_ ?_
          (by omg)
        · rw [hexp_v, ite_neg' hE0]
        · omg
      have hunn : toNat σ un.1 = 2 ^ D :=
        unit_value σ dr.1 un.1 sp.width _ D hdl hexW hd hDw hdrn (by omg) r2
      have hubits : bits σ un.1 = List.replicate D false ++ true ::
          List.replicate (sp.width - D - 1) false := by
        have := eq_unitShape (bits σ un.1) D (by simpa [toNat] using hunn)
          (by rw [length_bits, hunl]; exact hDw)
        rwa [length_bits, hunl] at this
      have hlmn : toNat σ lm.1 = 2 ^ D - 1 := r3.2.2.2 D hunn (by rw [hunl]; exact hDw)
      have hlmbits : bits σ lm.1 = List.replicate D true ++ List.replicate (sp.width - D) false := by
        have := eq_maskShape (bits σ lm.1) D (by simpa [toNat] using hlmn)
          (by rw [length_bits, hlml]; omg)
        rwa [length_bits, hlml] at this
      have hlkb : bits σ lk.1 = bits σ lm.1 := by rw [r7.2, ite_neg' a1]
      have hutn : toNat σ ut.1 = 2 ^ D := by
        have h8 := r8.2
        rw [ite_neg' a1] at h8
        show val (bits σ ut.1) = _
        rw [h8]; exact hunn
      have hpv' : toNat σ L = E * 2 ^ sp.f + F := by rw [hpv, Nat.mul_comm]; omg
      have hsrcn : toNat σ (L ++ [m]) = (E * 2 ^ sp.f + F) + 2 ^ (sp.f + sp.e) * (m.eval σ).toNat := by
        rw [toNat_concat, hLl, hpv']
      have hbsv : val (bits σ (L ++ [m])) = (E * 2 ^ sp.f + F) +
          2 ^ (sp.f + sp.e) * (m.eval σ).toNat := hsrcn
      have hbsl : (bits σ (L ++ [m])).length = sp.width := by rw [length_bits]; exact hsrcl
      have hDfe : D < sp.f + sp.e := by omg
      have hmkb : bits σ mk.1 = List.replicate D false ++ (bits σ (L ++ [m])).drop D := by
        rw [r16.2, hlkb, hlmbits]
        have hl : (bits σ (L ++ [m])).length = D + (sp.width - D) := by rw [hbsl]; omg
        exact zipWith_mask D (sp.width - D) (bits σ (L ++ [m])) hl
      have hmkn : toNat σ mk.1 = (E * 2 ^ sp.f + F) / 2 ^ D * 2 ^ D +
          2 ^ (sp.f + sp.e) * (m.eval σ).toNat := by
        unfold toNat
        rw [hmkb, val_mask_clear, hbsv, div_clear_add _ _ _ _ (by omg)]
      have hlo : lo.1.eval σ = decide ((E * 2 ^ sp.f + F) / 2 ^ D % 2 = 1) := by
        rw [r9, any_eval, r4.2.2.2.1, hubits, any_zipWith_unit D _ _ (by rw [hbsl]; omg),
          getD_eq_testBit D _ (by rw [hbsl]; omg), hbsv, div_add_pow_parity _ _ _ _ hDfe]
      have hro : ro.1.eval σ = decide ((E * 2 ^ sp.f + F) / 2 ^ (D - 1) % 2 = 1) := by
        rw [r11, any_eval, r4.2.2.2.2.1, hubits, tail_unitShape D _ hD1,
          any_zipWith_unit (D - 1) _ _ (by rw [hbsl]; omg),
          getD_eq_testBit (D - 1) _ (by rw [hbsl]; omg), hbsv,
          div_add_pow_parity _ _ _ _ (by omg)]
      have hso : so.1.eval σ = decide ((E * 2 ^ sp.f + F) % 2 ^ (D - 1) ≠ 0) := by
        rw [r13, any_eval, r4.2.2.2.2.2, hlmbits, tail_maskShape D _ hD1,
          any_zipWith_mask, any_id_eq, val_take, hbsv, mod_add_pow_mul _ _ _ _ (by omg)]
      have hlsb : lsb.1.eval σ = lo.1.eval σ := by rw [r10]; simp [Lit.eval_not, a1]
      have hrbit : rbit.1.eval σ = ro.1.eval σ := by rw [r12, ite_neg' a1]
      have hstick : sticky.1.eval σ = so.1.eval σ := by rw [r14, ite_neg' a1]
      have hinc : inc.1.eval σ = roundUpC rm (m.eval σ) (lsb.1.eval σ) (rbit.1.eval σ)
          (sticky.1.eval σ) := by
        rw [r15, roundUpEval_denotes mb hdn]
        simp [fSignBit, signBit_concat]
      obtain ⟨hpl, heq⟩ := rti_case_ge1 sp rm (m.eval σ) E F D hFl hEb hEm hD1 hDf hDE hodd
        (inc.1.eval σ) (lsb.1.eval σ) (rbit.1.eval σ) (sticky.1.eval σ)
        (by rw [hlsb, hlo]) (by rw [hrbit, hro]) (by rw [hstick, hso]) hinc
      have hmx : sp.maxExp * 2 ^ sp.f < 2 ^ (sp.f + sp.e) := by
        have hm : sp.maxExp < 2 ^ sp.e := by unfold FSpec.maxExp; have := two_pow_pos sp.e; omg
        rw [Nat.pow_add, Nat.mul_comm (2 ^ sp.f)]
        exact Nat.mul_lt_mul_of_pos_right hm (two_pow_pos _)
      have hr18 := select_toNat r18.2
      have hsm : toNat σ sm.1 = (toNat σ mk.1 + toNat σ ut.1) % 2 ^ sp.width := by
        obtain ⟨hl17, hv17⟩ := r17
        simp only [Bool.false_eq_true, ite_false, hmkl] at hv17
        have : ((toNat σ sm.1 : Nat) : Int) =
            (((toNat σ mk.1 + toNat σ ut.1) % 2 ^ sp.width : Nat) : Int) := by
          push_cast; exact hv17
        exact_mod_cast this
      have hrsn : toNat σ rs.1 = (m.eval σ).toNat * 2 ^ (sp.f + sp.e) +
          ((E * 2 ^ sp.f + F) / 2 ^ D * 2 ^ D + (inc.1.eval σ).toNat * 2 ^ D) := by
        rw [hr18]
        have hsg := Bool.toNat_le_one (m.eval σ)
        have hw2 : 2 ^ sp.width = 2 * 2 ^ (sp.f + sp.e) := by
          unfold FSpec.width; rw [Nat.pow_succ]; omg
        have hsgm : (m.eval σ).toNat * 2 ^ (sp.f + sp.e) ≤ 2 ^ (sp.f + sp.e) := by
          cases m.eval σ <;> simp
        cases hi : inc.1.eval σ
        · simp only [Bool.false_eq_true, ite_false, hmkn, Bool.toNat_false, Nat.zero_mul]
          have hc2 : 2 ^ (sp.f + sp.e) * (m.eval σ).toNat =
              (m.eval σ).toNat * 2 ^ (sp.f + sp.e) := Nat.mul_comm _ _
          omg
        · simp only [ite_true, hsm, hmkn, hutn, Bool.toNat_true, Nat.one_mul]
          rw [hi] at hpl
          simp only [Bool.toNat_true, Nat.one_mul] at hpl
          have hc2 : 2 ^ (sp.f + sp.e) * (m.eval σ).toNat =
              (m.eval σ).toNat * 2 ^ (sp.f + sp.e) := Nat.mul_comm _ _
          rw [Nat.mod_eq_of_lt (by omg)]
          omg
      rw [decode_of_val sp (bits σ rs.1) (m.eval σ) _ hresl' (by
        show toNat σ rs.1 = _; rw [hrsn]) hpl]
      exact heq

end Floatbv
