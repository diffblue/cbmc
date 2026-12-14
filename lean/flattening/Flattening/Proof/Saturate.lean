/-
Module: `saturating_add_sub`

The result of `saturating_add_sub` is the exact sum or difference clamped to
the representable range: for `UNSIGNED` to `[0, 2^n - 1]`
(`saturatingAddSub_unsigned_enc`), for `SIGNED` to `[-2^(n-1), 2^(n-1) - 1]`
(`saturatingAddSub_signed_enc`).
-/

import Flattening.Proof.SignedOverflow
import Flattening.Proof.Static

namespace Flattening

variable (P : PropIface)

/-! ## Arithmetic core -/

/-- Which way a signed addition `a + t + ci` overflows, from the sign bits. -/
theorem signed_sat_arith (h la lt lr : Nat) (pa pt pr co ci : Bool)
    (hla : la < h) (hlt : lt < h) (hlr : lr < h)
    (hs : lr + h * pr.toNat + 2 * h * co.toNat =
      la + h * pa.toNat + (lt + h * pt.toNat) + ci.toNat) :
    (((!pa) && (!pt) && pr) = true ↔
      (h : Int) ≤ ((la : Int) - h * pa.toNat) + ((lt : Int) - h * pt.toNat) + ci.toNat) ∧
    ((pa && pt && (!pr)) = true ↔
      ((la : Int) - h * pa.toNat) + ((lt : Int) - h * pt.toNat) + ci.toNat < -(h : Int)) := by
  cases pa <;> cases pt <;> cases pr <;> cases co <;> cases ci <;> simp at hs ⊢ <;> omega

theorem signedSat_spec {σ : Asg} {L1 L2 L3 : Bv} {m1 m2 m3 : Lit} {co ci : Bool}
    (h2 : L2.length = L1.length) (h3 : L3.length = L1.length)
    (hv : toNat σ (L3 ++ [m3]) + 2 ^ (L1.length + 1) * co.toNat =
      toNat σ (L1 ++ [m1]) + toNat σ (L2 ++ [m2]) + ci.toNat) :
    (((!m1.eval σ) && (!m2.eval σ) && m3.eval σ) = true ↔
      (2 : Int) ^ L1.length ≤ toInt σ (L1 ++ [m1]) + toInt σ (L2 ++ [m2]) + ci.toNat) ∧
    ((m1.eval σ && m2.eval σ && (!m3.eval σ)) = true ↔
      toInt σ (L1 ++ [m1]) + toInt σ (L2 ++ [m2]) + ci.toNat < -(2 : Int) ^ L1.length) := by
  have e2 : toNat σ L2 < 2 ^ L1.length := by
    have := toNat_lt σ L2; rwa [h2] at this
  have e3 : toNat σ L3 < 2 ^ L1.length := by
    have := toNat_lt σ L3; rwa [h3] at this
  have hp : 2 ^ (L1.length + 1) = 2 * 2 ^ L1.length := by
    rw [Nat.pow_succ, Nat.mul_comm]
  simp only [toNat_concat, h2, h3, hp] at hv
  have hv' : toNat σ L3 + 2 ^ L1.length * (m3.eval σ).toNat +
      2 * 2 ^ L1.length * co.toNat =
      toNat σ L1 + 2 ^ L1.length * (m1.eval σ).toNat +
        (toNat σ L2 + 2 ^ L1.length * (m2.eval σ).toNat) + ci.toNat := hv
  have := signed_sat_arith (2 ^ L1.length) (toNat σ L1) (toNat σ L2) (toNat σ L3)
    (m1.eval σ) (m2.eval σ) (m3.eval σ) co ci (toNat_lt σ L1) e2 e3 hv'
  simp only [toInt_concat, h2]
  push_cast at this
  exact this

/-! ## The bits of the signed result -/

/-- The result bits of the signed case: all but the sign bit are
`(to_max || x) && !to_min`, the sign bit is `(to_min || sum sign) && !to_max`. -/
def satList (sa nb ssum : Bool) (low : List Bool) : List Bool :=
  low.map (fun x => ((!sa && nb && ssum) || x) && !(sa && !nb && !ssum)) ++
    [((sa && !nb && !ssum) || ssum) && !(!sa && nb && ssum)]

theorem sval_satList (sa nb ssum : Bool) (low : List Bool) :
    sval (satList sa nb ssum low) =
      if ((!sa) && nb && ssum) = true then (2 : Int) ^ low.length - 1
      else if (sa && (!nb) && (!ssum)) = true then -(2 : Int) ^ low.length
      else sval (low ++ [ssum]) := by
  have hT : low.map (fun _ => true) = List.replicate low.length true := by
    simp [List.map_const']
  have hF : low.map (fun _ => false) = List.replicate low.length false := by
    simp [List.map_const']
  have hI : low.map (fun x => x) = low := List.map_id' low
  have h1 : ((val (List.replicate low.length true) : Nat) : Int) + 1 = (2 : Int) ^ low.length := by
    exact_mod_cast val_replicate_true low.length
  have h0 := val_replicate_false low.length
  cases sa <;> cases nb <;> cases ssum <;>
    simp [satList, hT, hF, hI, sval_concat, h0] <;> omega

/-! ## The bit loops -/

theorem saturateUnsigned_enc (subtract : Bool) (co : Lit) : ∀ (xs : Bv) (s : P.St),
    co.Below (P.next s) → HasBelow.below (P.next s) xs →
    Encodes P s (saturateUnsigned P subtract co xs s) (fun _ => True)
      (fun σ r => r.length = xs.length ∧
        bits σ r = (bits σ xs).map
          (fun x => if subtract then x && co.eval σ else x || co.eval σ))
  | [], s, _, _ => Encodes.pure (Bv.below_nil _) (fun σ => by simp)
  | x :: xs, s, hc, hx => by
    rw [Bv.below_cons] at hx
    simp only [saturateUnsigned]
    have e : Encodes P s (if subtract then P.land x co s else P.lor x co s) (fun _ => True)
        (fun σ o => o.eval σ = if subtract then x.eval σ && co.eval σ
          else x.eval σ || co.eval σ) := by
      cases subtract
      · exact P.lor_enc hx.1 hc
      · exact P.land_enc hx.1 hc
    refine Encodes.bind e fun l1 b1 => ?_
    refine Encodes.bind (saturateUnsigned_enc subtract co xs _ (hc.mono l1)
      (HasBelow.mono l1 hx.2)) fun l2 b2 => ?_
    refine Encodes.pure (Bv.below_cons.mpr ⟨b1.mono l2, b2⟩) ?_
    intro σ ⟨hlen, hv⟩ e
    simp only [List.length_cons, hlen, bits_cons, hv, e, true_and, List.map_cons]

theorem saturateSignedLow_enc (tm tl : Lit) : ∀ (xs : Bv) (s : P.St),
    tm.Below (P.next s) → tl.Below (P.next s) → HasBelow.below (P.next s) xs →
    Encodes P s (saturateSignedLow P tm tl xs s) (fun _ => True)
      (fun σ r => r.length = xs.length ∧
        bits σ r = (bits σ xs).map
          (fun x => (tm.eval σ || x) && !tl.eval σ))
  | [], s, _, _, _ => Encodes.pure (Bv.below_nil _) (fun σ => by simp)
  | x :: xs, s, hm, hn, hx => by
    rw [Bv.below_cons] at hx
    simp only [saturateSignedLow]
    refine Encodes.bind (P.lor_enc hm hx.1) fun l1 b1 => ?_
    refine Encodes.bind (P.land_enc b1 (Lit.below_not.mpr (hn.mono l1))) fun l2 b2 => ?_
    refine Encodes.bind (saturateSignedLow_enc tm tl xs _ (hm.mono (Nat.le_trans l1 l2))
      (hn.mono (Nat.le_trans l1 l2)) (HasBelow.mono (Nat.le_trans l1 l2) hx.2)) fun l3 b3 => ?_
    refine Encodes.pure (Bv.below_cons.mpr ⟨b2.mono l3, b3⟩) ?_
    intro σ ⟨hlen, hv⟩ e2 e1
    simp only [List.length_cons, hlen, bits_cons, hv, e2, e1, true_and, List.map_cons,
      Lit.eval_not]

theorem val_map_id {f : Bool → Bool} (h : ∀ x, f x = x) : ∀ bs : List Bool,
    val (bs.map f) = val bs
  | [] => rfl
  | x :: xs => by simp [h, val_map_id h xs]

theorem val_map_true {f : Bool → Bool} (h : ∀ x, f x = true) : ∀ bs : List Bool,
    val (bs.map f) + 1 = 2 ^ bs.length
  | [] => rfl
  | x :: xs => by
    have := val_map_true h xs
    simp only [List.map_cons, val_cons, h, Bool.toNat_true, List.length_cons, Nat.pow_succ]
    omega

theorem val_map_false {f : Bool → Bool} (h : ∀ x, f x = false) : ∀ bs : List Bool,
    val (bs.map f) = 0
  | [] => rfl
  | x :: xs => by simp [h, val_map_false h xs]

/-! ## `saturating_add_sub` -/

/-- Unsigned: the sum is capped at `2^n - 1`, the difference at `0`. -/
theorem saturatingAddSub_unsigned_enc {s : P.St} {a b : Bv} (subtract : Bool)
    (hl : a.length = b.length)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (saturatingAddSub P a b subtract .unsigned s) (fun _ => True)
      (fun σ r => r.length = a.length ∧
        toNat σ r = if subtract then toNat σ a - toNat σ b
          else min (toNat σ a + toNat σ b) (2 ^ a.length - 1)) := by
  unfold saturatingAddSub
  dsimp only
  have hb' : HasBelow.below (P.next s) (if subtract then inverted b else b) := by
    cases subtract
    · exact hb
    · exact below_inverted hb
  have hl' : a.length = (if subtract then inverted b else b).length := by
    cases subtract <;> simp [hl]
  refine Encodes.bind (adder_enc P a _ (Lit.const subtract) s hl' ha hb' trivial) fun l1 b1 => ?_
  refine (saturateUnsigned_enc P subtract _ _ _ b1.2 b1.1).mono ?_
  intro σ _ ⟨hlen, hbits⟩ ⟨hlen1, hv⟩
  refine ⟨by rw [hlen, hlen1], ?_⟩
  have hn := toNat_lt σ (adder P a (if subtract then inverted b else b) (Lit.const subtract) s).1.1
  rw [hlen1] at hn
  have hi := toNat_inverted σ b
  rw [← hl] at hi
  have hp := two_pow_pos a.length
  show val (bits σ _) = _
  rw [hbits]
  generalize (adder P a (if subtract then inverted b else b) (Lit.const subtract) s).1.1 = sum
    at *
  generalize hc : (adder P a (if subtract then inverted b else b) (Lit.const subtract) s).1.2.eval σ
    = co at *
  have hv0 := val_lt (bits σ sum)
  simp only [length_bits, hlen1] at hv0
  have hvl : toNat σ sum = val (bits σ sum) := rfl
  cases subtract <;> cases co
  · have := val_map_id (f := fun x => if false = true then x && false else x || false)
      (by intro x; simp) (bits σ sum)
    simp only [Bool.false_eq_true, ite_false, Bool.toNat_false, Lit.eval_const] at hv this ⊢
    generalize 2 ^ a.length = N at *
    omega
  · have := val_map_true (f := fun x => if false = true then x && true else x || true)
      (by intro x; simp) (bits σ sum)
    simp only [Bool.false_eq_true, ite_false, Bool.toNat_false, Bool.toNat_true,
      Lit.eval_const, length_bits, hlen1] at hv this ⊢
    generalize 2 ^ a.length = N at *
    omega
  · have := val_map_false (f := fun x => if true = true then x && false else x || false)
      (by intro x; simp) (bits σ sum)
    simp only [ite_true, Bool.toNat_true, Bool.toNat_false, Lit.eval_const] at hv this ⊢
    generalize 2 ^ a.length = N at *
    omega
  · have := val_map_id (f := fun x => if true = true then x && true else x || true)
      (by intro x; simp) (bits σ sum)
    simp only [ite_true, Bool.toNat_true, Lit.eval_const] at hv this ⊢
    generalize 2 ^ a.length = N at *
    omega

/-! ## The signed case -/

/-- What `saturating_add_sub` does after the adder in the signed case, with
`nsb` the literal `subtract ? sign_bit(op1) : !sign_bit(op1)`. -/
def satSignedTail (a : Bv) (nsb : Lit) (sum : Bv) (s : P.St) : Bv × P.St :=
  let toMax := P.landL [(signBit a).not, nsb, signBit sum] s
  let toMin := P.landL [signBit a, nsb.not, (signBit sum).not] toMax.2
  let low := saturateSignedLow P toMax.1 toMin.1 sum.dropLast toMin.2
  let o := P.lor toMin.1 (signBit sum) low.2
  let top := P.land o.1 toMax.1.not o.2
  (low.1 ++ [top.1], top.2)

theorem satSignedTail_enc {s : P.St} {a sum : Bv} {nsb : Lit} (hs : sum ≠ [])
    (ha : HasBelow.below (P.next s) a) (hsum : HasBelow.below (P.next s) sum)
    (hn : nsb.Below (P.next s)) :
    Encodes P s (satSignedTail P a nsb sum s) (fun _ => True)
      (fun σ r => r.length = sum.length ∧
        bits σ r = satList ((signBit a).eval σ) (nsb.eval σ) ((signBit sum).eval σ)
          (bits σ sum.dropLast)) := by
  unfold satSignedTail
  have hsa := signBit_below ha
  have hss := signBit_below hsum
  have hsd : HasBelow.below (P.next s) sum.dropLast :=
    fun l hl => hsum l ((List.dropLast_sublist sum).subset hl)
  refine Encodes.bind (P.landL_enc (l := [(signBit a).not, nsb, signBit sum])
    (by simp [HasBelow.list_cons, hsa, hn, hss])) fun l1 b1 => ?_
  refine Encodes.bind (P.landL_enc (l := [signBit a, nsb.not, (signBit sum).not])
    (by simp [HasBelow.list_cons, hsa.mono l1, hn.mono l1, hss.mono l1])) fun l2 b2 => ?_
  refine Encodes.bind (saturateSignedLow_enc P _ _ sum.dropLast _ (b1.mono l2) b2
    (HasBelow.mono (Nat.le_trans l1 l2) hsd)) fun l3 b3 => ?_
  refine Encodes.bind (P.lor_enc (b2.mono l3) (hss.mono (Nat.le_trans l1 (Nat.le_trans l2 l3))))
    fun l4 b4 => ?_
  have eL := P.land_enc b4 (Lit.below_not.mpr (b1.mono (Nat.le_trans l2 (Nat.le_trans l3 l4))))
  refine eL.post (Bv.below_append.mpr ⟨HasBelow.mono (Nat.le_trans l4 eL.next_le) b3,
    fun l hl => by rw [List.mem_singleton.mp hl]; exact eL.below⟩) ?_
  intro σ _ etop elor ⟨hlen, hlow⟩ emin emax
  refine ⟨?_, ?_⟩
  · obtain ⟨L, m, hL⟩ := concat_of_ne_nil hs
    subst hL
    simp only [dropLast_concat'] at hlen
    simp [hlen]
  · simp only [bits_append, hlow, satList, bits_cons, bits_nil, etop, elor, emin, emax,
      Lit.eval_not, List.all_cons, List.all_nil]
    generalize (signBit a).eval σ = x
    generalize nsb.eval σ = y
    generalize (signBit sum).eval σ = z
    cases x <;> cases y <;> cases z <;> simp

/-- The exact value `S`, clamped to `[-h, h - 1]`. -/
def clamp (h S : Int) : Int := if h ≤ S then h - 1 else if S < -h then -h else S

/-- The value of the saturated bits, from the relation `adder` gives. -/
theorem sval_sat_value {σ : Asg} {a t sum : Bv} {nsb : Lit} {co ci : Bool}
    (hne : a ≠ []) (hlt : t.length = a.length) (hls : sum.length = a.length)
    (hn : nsb.eval σ = !((signBit t).eval σ))
    (hv : toNat σ sum + 2 ^ a.length * co.toNat = toNat σ a + toNat σ t + ci.toNat) :
    sval (satList ((signBit a).eval σ) (nsb.eval σ) ((signBit sum).eval σ)
        (bits σ sum.dropLast)) =
      clamp ((2 : Int) ^ (a.length - 1)) (toInt σ a + toInt σ t + ci.toNat) := by
  obtain ⟨L1, m1, rfl⟩ := concat_of_ne_nil hne
  obtain ⟨L2, m2, rfl⟩ := concat_of_ne_nil (a := t) (by
    intro h; rw [h] at hlt; simp at hlt)
  obtain ⟨L3, m3, rfl⟩ := concat_of_ne_nil (a := sum) (by
    intro h; rw [h] at hls; simp at hls)
  simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlt hls
  simp only [signBit_concat, dropLast_concat'] at hn ⊢
  simp only [List.length_append, List.length_singleton] at hv
  have spec := signedSat_spec (σ := σ) (co := co) (ci := ci) hlt hls hv
  have spec2 := (signedAdd_spec (σ := σ) (co := co) (ci := ci) hlt hls hv).2
  rw [sval_satList, hn]
  simp only [length_bits, hls, List.length_append, List.length_singleton, Nat.add_sub_cancel,
    Bool.not_not]
  have hh : sval (bits σ L3 ++ [m3.eval σ]) = toInt σ (L3 ++ [m3]) := by simp [toInt, bits]
  rw [hh]
  simp only [clamp, spec.1, spec.2]
  split
  · rfl
  · split
    · rfl
    · exact spec2 ⟨by omega, by omega⟩

theorem inverted_concat (L : Bv) (m : Lit) :
    inverted (L ++ [m]) = inverted L ++ [m.not] := by simp [inverted]

/-- Signed: the exact sum or difference, clamped to `[-2^(n-1), 2^(n-1) - 1]`. -/
theorem saturatingAddSub_signed_enc {s : P.St} {a b : Bv} (subtract : Bool) (hne : a ≠ [])
    (hl : a.length = b.length)
    (ha : HasBelow.below (P.next s) a) (hb : HasBelow.below (P.next s) b) :
    Encodes P s (saturatingAddSub P a b subtract .signed s) (fun _ => True)
      (fun σ r => r.length = a.length ∧
        toInt σ r = clamp ((2 : Int) ^ (a.length - 1))
          (toInt σ a + (if subtract then -toInt σ b else toInt σ b))) := by
  obtain ⟨L2, m2, rfl⟩ := concat_of_ne_nil (a := b) (by
    intro h; rw [h] at hl
    exact hne (List.length_eq_zero_iff.mp hl))
  unfold saturatingAddSub
  dsimp only
  have hb' : HasBelow.below (P.next s) (if subtract then inverted (L2 ++ [m2]) else L2 ++ [m2]) := by
    cases subtract
    · exact hb
    · exact below_inverted hb
  have hl' : a.length = (if subtract then inverted (L2 ++ [m2]) else L2 ++ [m2]).length := by
    cases subtract <;> simp [hl]
  have hm2 : m2.Below (P.next s) := by
    rw [Bv.below_append] at hb; exact hb.2 m2 (List.mem_singleton_self m2)
  have hsum := adder_length P a _ (Lit.const subtract) s hl'
  refine Encodes.bind (adder_enc P a _ (Lit.const subtract) s hl' ha hb' trivial) fun l1 b1 => ?_
  have e := satSignedTail_enc P (s := (adder P a
      (if subtract then inverted (L2 ++ [m2]) else L2 ++ [m2]) (Lit.const subtract) s).2)
    (a := a) (sum := (adder P a (if subtract then inverted (L2 ++ [m2]) else L2 ++ [m2])
      (Lit.const subtract) s).1.1)
    (nsb := if subtract then signBit (L2 ++ [m2]) else (signBit (L2 ++ [m2])).not)
    (by intro h; rw [h] at hsum; exact hne (List.length_eq_zero_iff.mp hsum.symm))
    (HasBelow.mono l1 ha) b1.1
    (by rw [signBit_concat]; cases subtract
        · exact Lit.below_not.mpr (hm2.mono l1)
        · exact hm2.mono l1)
  refine e.mono ?_
  intro σ _ ⟨hlen, hbits⟩ ⟨hlen1, hv⟩
  refine ⟨by rw [hlen, hlen1], ?_⟩
  show sval (bits σ _) = _
  rw [hbits]
  have hv' : toNat σ (adder P a (if subtract then inverted (L2 ++ [m2]) else L2 ++ [m2])
        (Lit.const subtract) s).1.1 + 2 ^ a.length * (Lit.eval σ (adder P a
        (if subtract then inverted (L2 ++ [m2]) else L2 ++ [m2])
        (Lit.const subtract) s).1.2).toNat =
      toNat σ a + toNat σ (if subtract then inverted (L2 ++ [m2]) else L2 ++ [m2]) +
        subtract.toNat := by simpa using hv
  have h := sval_sat_value (σ := σ) (a := a)
    (t := if subtract then inverted (L2 ++ [m2]) else L2 ++ [m2]) (nsb := if subtract then
      signBit (L2 ++ [m2]) else (signBit (L2 ++ [m2])).not) hne (by cases subtract <;> simp [hl]) hsum (by
      cases subtract
      · simp [signBit_concat]
      · simp [inverted_concat, signBit_concat]) hv'
  rw [h]
  cases subtract
  · simp
  · simp only [ite_true, toInt_inverted, Bool.toNat_true]
    congr 1
    omega

end Flattening
