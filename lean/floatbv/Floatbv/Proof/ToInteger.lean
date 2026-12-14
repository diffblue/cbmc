/-
Module: `to_integer` computes the truncated value

`toInteger_enc`: under the precondition `round_to_zero` (which the code
does not look at), `to_integer(src, dest, is_signed)` returns the
magnitude of the value truncated toward zero, negated (two's complement)
for a negative sign when `is_signed`, modulo `2^dest`, as `toIntegerSpec`
(`Spec/ToInteger.lean`) says.  Magnitudes of `2^max(f+1, dest)` or more,
NaN and infinity give `0`.
-/

import Floatbv.Proof.ToIntegerMath
import Floatbv.Impl.ToInteger

namespace Floatbv

open Flattening

variable (P : PropIface) (sp : FSpec)

/-! ## Helpers -/

/-- `landAll`: every bit is anded with `c`. -/
theorem landAll_gate_enc (c : Lit) : ∀ (xs : Bv) (s : P.St), c.Below (P.next s) →
    HasBelow.below (P.next s) xs →
    Encodes P s (landAll P c xs s) (fun _ => True)
      (fun σ r => r.length = xs.length ∧
        bits σ r = (bits σ xs).map (fun b => b && c.eval σ))
  | [], s, _, _ => Encodes.pure (Bv.below_nil _) (fun σ => ⟨rfl, rfl⟩)
  | x :: xs, s, hc, hx => by
    rw [Bv.below_cons] at hx
    simp only [landAll]
    refine Encodes.bind (P.land_enc hx.1 hc) fun l1 b1 => ?_
    refine Encodes.bind (landAll_gate_enc c xs _ (hc.mono l1) (HasBelow.mono l1 hx.2))
      fun l2 b2 => ?_
    refine Encodes.pure (Bv.below_cons.mpr ⟨b1.mono l2, b2⟩) ?_
    intro σ ⟨hlen, hv⟩ e
    simp [hlen, hv, e]

theorem toNat_landAll {σ : Asg} {c : Lit} {xs r : Bv}
    (h : bits σ r = (bits σ xs).map (fun b => b && c.eval σ)) :
    toNat σ r = if c.eval σ then toNat σ xs else 0 := by
  unfold toNat
  rw [h]
  cases hc : c.eval σ
  · simp only [Bool.and_false, Bool.false_eq_true, ite_false]
    induction bits σ xs with
    | nil => rfl
    | cons b bs ih => simp [ih]
  · simp

/-- The sign bit of a nonempty vector is set iff the value is negative. -/
theorem eval_signBit_iff (σ : Asg) (r : Bv) (h : r ≠ []) :
    (signBit r).eval σ = decide (toInt σ r < 0) := by
  obtain ⟨L, m, rfl⟩ := concat_of_ne_nil h
  rw [signBit_concat]
  have := msb_iff_neg (bits σ L) (m.eval σ)
  simp only [toInt, bits_append, bits_cons, bits_nil]
  by_cases hm : m.eval σ = true
  · simp [hm] at this ⊢; exact this
  · simp [hm] at this ⊢; exact this

theorem le_two_pow_addressBits (n : Nat) : n ≤ 2 ^ addressBits n := by
  unfold addressBits
  by_cases h : n ≤ 2
  · rw [ite_pos' h]; simp; omega
  · rw [ite_neg' h]
    have := @Nat.lt_log2_self (n - 1)
    omega

theorem toIntMag_lt (sp : FSpec) (dest : Nat) (v : FVal) : toIntMag sp dest v < 2 ^ dest := by
  cases v <;> simp [toIntMag, Nat.mod_lt _ (two_pow_pos dest), two_pow_pos dest]

theorem below_extension_u {n : Nat} {bv : Bv} (h : HasBelow.below n bv) (m : Nat) (rep : Rep) :
    HasBelow.below n (extension bv m rep) := by
  unfold extension
  rw [Bv.below_append]
  refine ⟨fun l hl => h l (List.mem_of_mem_take hl), ?_⟩
  intro l hl
  rw [List.eq_of_mem_replicate hl]
  split
  · have : HasBelow.below n [signBit bv] := by
      simp only [signBit, List.getLastD_eq_getLast?]
      intro l hl
      rw [List.mem_singleton] at hl
      subst hl
      cases hs : bv.getLast? with
      | none => trivial
      | some x => exact h x (List.mem_of_getLast? hs)
    exact this _ (List.mem_singleton_self _)
  · trivial

theorem length_extension_u (bv : Bv) (m : Nat) (rep : Rep) (h : bv.length ≤ m) :
    (extension bv m rep).length = m := by
  unfold extension; simp; omega

/-- The numbers of `to_integer`. -/
theorem mag_eq (σ : Asg) (src : Bv) (u : UFloat) (dest k dw dist res : Nat)
    (hw : WF sp src) (hspec : UnpackSpec sp σ src u)
    (hn : sp.f + 1 + k = max (sp.f + 1) dest)
    (hdw1 : sp.f + 1 + k ≤ 2 ^ dw) (hdw2 : sp.e ≤ dw)
    (hd : (dist : Int) = (((sp.f + 1 + k : Nat) : Int) - 1 - toInt σ u.exponent) % (2 : Int) ^ dw)
    (hres : res = if toInt σ u.exponent < 0 then 0 else toNat σ u.fraction * 2 ^ k / 2 ^ dist) :
    res % 2 ^ dest = toIntMag sp dest (decodeBv sp σ src) := by
  have hex := hspec.exponent_val
  have hfv := hspec.fraction_val
  rw [hex] at hd hres
  rw [hfv] at hres
  have hcore := toInt_core sp (expField sp (bits σ src)) (fracField sp (bits σ src))
    (expField_lt sp σ src hw) (fracField_lt sp σ src hw) k dw dist hdw1 hdw2 hd
  rw [← hres] at hcore
  rw [hcore]
  unfold decodeBv decode toIntMag
  dsimp only
  generalize expField sp (bits σ src) = E at *
  generalize fracField sp (bits σ src) = F at *
  generalize signField (bits σ src) = S at *
  rw [← hn]
  by_cases h1 : E = sp.maxExp
  · by_cases h2 : F = 0 <;> simp [h1, h2]
  · simp only [h1, ite_false]

theorem mag_chain (σ : Asg) (src : Bv) (u : UFloat) (fraction dist sh res : Bv)
    (dest k dw : Nat) (hw : WF sp src) (hspec : UnpackSpec sp σ src u)
    (hel : u.exponent.length = sp.e) (hexne : u.exponent ≠ [])
    (hn : sp.f + 1 + k = max (sp.f + 1) dest)
    (hdw1 : sp.f + 1 + k ≤ 2 ^ dw) (hdw2 : sp.e ≤ dw) (hdw3 : dw ≤ sizeTBits)
    (hfrl : fraction.length = sp.f + 1 + k)
    (hfv : toNat σ fraction = toNat σ u.fraction * 2 ^ k)
    (hdl : dist.length = dw)
    (hdist : (toNat σ dist : Int) =
      ((toNat σ (buildConstant (((sp.f + 1 + k - 1 : Nat)) : Int) dw) : Int) +
        -(toNat σ (signExt u.exponent dw) : Int)) % (2 : Int) ^ dw)
    (hsh : toNat σ sh = shiftVal .lright fraction.length (toNat σ fraction)
      (encDistFrom σ dist 0))
    (hres : bits σ res = (bits σ sh).map (fun b => b && (signBit u.exponent).not.eval σ)) :
    toNat σ (res.take dest) = toIntMag sp dest (decodeBv sp σ src) := by
  have hsx : (signExt u.exponent dw).length = dw := length_extension_u _ _ _ (by omega)
  have hsext : toInt σ (signExt u.exponent dw) = toInt σ u.exponent := by
    obtain ⟨L, m, h⟩ := concat_of_ne_nil hexne
    rw [h]
    unfold signExt
    exact toInt_signExtension σ L m dw (by rw [h] at hel; simp at hel; omega)
  have h1 := toInt_emod σ (signExt u.exponent dw)
  rw [hsx, hsext] at h1
  have h2 := toNat_buildConstant_int σ (((sp.f + 1 + k - 1 : Nat)) : Int) dw
  rw [← h1, h2] at hdist
  have hd' : (toNat σ dist : Int) =
      (((sp.f + 1 + k : Nat) : Int) - 1 - toInt σ u.exponent) % (2 : Int) ^ dw := by
    rw [hdist, ← Int.sub_eq_add_neg, ← Int.sub_emod]
    congr 1
    have : ((sp.f + 1 + k - 1 : Nat) : Int) = ((sp.f + 1 + k : Nat) : Int) - 1 := by omega
    rw [this]
  have hD : encDistFrom σ dist 0 = toNat σ dist := encDist_eq_toNat σ dist (by omega)
  rw [hD, hfrl] at hsh
  have hr := toNat_landAll hres
  rw [Lit.eval_not, eval_signBit_iff σ u.exponent hexne, hsh] at hr
  simp only [shiftVal] at hr
  rw [hfv] at hr
  rw [toNat_take]
  refine mag_eq sp σ src u dest k dw (toNat σ dist) _ hw hspec hn hdw1 hdw2 hd' ?_
  rw [hr]
  by_cases hn' : toInt σ u.exponent < 0 <;> simp [hn']

theorem toIntegerShift_enc {s : P.St} (u : UFloat) (src : Bv) (fraction : Bv) (dest : Nat)
    (signed : Bool) (k : Nat)
    (hel : u.exponent.length = sp.e) (hb : HasBelow.below (P.next s) u)
    (hfb : HasBelow.below (P.next s) fraction) (hfrl : fraction.length = sp.f + 1 + k)
    (hn : sp.f + 1 + k = max (sp.f + 1) dest)
    (hfv : ∀ σ, toNat σ fraction = toNat σ u.fraction * 2 ^ k)
    (hd : max sp.e (addressBits (sp.f + 1 + k) + 1) ≤ sizeTBits) (hw : WF sp src) :
    Encodes P s (toIntegerShift P u fraction dest signed s) (fun _ => True)
      (fun σ r => UnpackSpec sp σ src u → r.length = dest ∧
        (toNat σ r : Int) = toIntegerSpec sp dest signed (decodeBv sp σ src)) := by
  obtain ⟨hsg, hinf, hz, hnan, hfr, hex⟩ := hb
  have hexne : u.exponent ≠ [] := by
    intro h; rw [h] at hel; have := sp.he; simp at hel; omega
  unfold toIntegerShift
  simp only [hel, hfrl]
  obtain ⟨dw, hdw⟩ : ∃ dw, dw = max sp.e (addressBits (sp.f + 1 + k) + 1) := ⟨_, rfl⟩
  rw [← hdw]
  have hdw1 : sp.f + 1 + k ≤ 2 ^ dw := by
    have := le_two_pow_addressBits (sp.f + 1 + k)
    have h2 : 2 ^ addressBits (sp.f + 1 + k) ≤ 2 ^ dw :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hdw2 : sp.e ≤ dw := by omega
  have hdw3 : dw ≤ sizeTBits := by omega
  have hsx : (signExt u.exponent dw).length = dw := length_extension_u _ _ _ (by omega)
  have hl0 : (buildConstant (((sp.f + 1 + k - 1 : Nat)) : Int) dw).length =
      (signExt u.exponent dw).length := by rw [length_buildConstant, hsx]
  have hsub : Encodes P s (sub P (buildConstant (((sp.f + 1 + k - 1 : Nat)) : Int) dw)
      (signExt u.exponent dw) s) (fun _ => True)
      (fun σ r => AddSubRel σ (buildConstant (((sp.f + 1 + k - 1 : Nat)) : Int) dw)
        (signExt u.exponent dw) true r) :=
    addSub_enc P true hl0 (below_buildConstant _ _ _) (below_extension_u hex _ _)
  refine Encodes.bind hsub fun l1 b1 => ?_
  refine Encodes.bind (shiftBv_enc P .lright (Or.inr rfl) (HasBelow.mono l1 hfb) b1)
    fun l2 b2 => ?_
  refine Encodes.bind (landAll_gate_enc P (signBit u.exponent).not _ _
    (Lit.below_not.mpr (Lit.Below.mono (by omega) (below_fSignBit hex))) b2) fun l3 b3 => ?_
  have hmag : ∀ σ (dist sh res : Bv), UnpackSpec sp σ src u →
      AddSubRel σ (buildConstant (((sp.f + 1 + k - 1 : Nat)) : Int) dw) (signExt u.exponent dw)
        true dist →
      (sh.length = fraction.length ∧ toNat σ sh = shiftVal .lright fraction.length
        (toNat σ fraction) (encDistFrom σ dist 0)) →
      (res.length = sh.length ∧
        bits σ res = (bits σ sh).map (fun b => b && (signBit u.exponent).not.eval σ)) →
      (res.take dest).length = dest ∧
      toNat σ (res.take dest) = toIntMag sp dest (decodeBv sp σ src) := by
    intro σ dist sh res hspec ⟨hl1, hv1⟩ ⟨hl2, hv2⟩ ⟨hl3, hv3⟩
    rw [length_buildConstant] at hl1 hv1
    simp only [ite_true] at hv1
    refine ⟨by rw [List.length_take, hl3, hl2, hfrl]; omega, ?_⟩
    exact mag_chain sp σ src u fraction dist sh res dest k dw hw hspec hel hexne hn hdw1 hdw2
      hdw3 hfrl (hfv σ) hl1 hv1 hv2 hv3
  have hsignf : ∀ σ, UnpackSpec sp σ src u → ∀ s' N,
      decodeBv sp σ src = .fin s' N → s' = u.sign.eval σ := by
    intro σ hspec s' N hv
    rw [hspec.sign]
    unfold decodeBv decode at hv
    dsimp only at hv
    split at hv
    · split at hv <;> simp at hv
    · simp at hv; first | exact hv.1 | exact hv.1.symm
  cases signed
  · simp only [Bool.false_eq_true, ite_false]
    refine Encodes.pure (below_take b3 : HasBelow.below _ (List.take dest _)) ?_
    intro σ h3 h2 h1 hspec
    obtain ⟨hlen, hval⟩ := hmag σ _ _ _ hspec h1 h2 h3
    refine ⟨hlen, ?_⟩
    rw [hval]
    generalize decodeBv sp σ src = v
    have hlt := toIntMag_lt sp dest v
    have : toIntegerSpec sp dest false v = (toIntMag sp dest v : Int) % (2 : Int) ^ dest := by
      cases v with
      | nan => simp [toIntegerSpec, toIntMag]
      | inf s' => simp [toIntegerSpec, toIntMag]
      | fin s' N => cases s' <;> simp [toIntegerSpec]
    rw [this, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)]
  · simp only [ite_true]
    refine (condNegate_enc P (below_take b3) (Lit.Below.mono (by omega) hsg)).mono ?_
    intro σ _ ⟨hlc, hvc⟩ h3 h2 h1 hspec
    obtain ⟨hlen, hval⟩ := hmag σ _ _ _ hspec h1 h2 h3
    refine ⟨by rw [hlc, hlen], ?_⟩
    rw [hvc, hlen, hval]
    have hs := hsignf σ hspec
    generalize decodeBv sp σ src = v at hs ⊢
    cases v with
    | nan => simp [toIntegerSpec, toIntMag]
    | inf s' => simp [toIntegerSpec, toIntMag]
    | fin s' N =>
      have := hs s' N rfl
      subst this
      cases u.sign.eval σ <;> simp [toIntegerSpec]

theorem below_zeros_u (n k : Nat) : HasBelow.below n (zeros k) := by
  intro l hl
  unfold zeros at hl
  rw [List.eq_of_mem_replicate hl]
  trivial

theorem toIntegerFrom_enc {s : P.St} (u : UFloat) (src : Bv) (dest : Nat) (signed : Bool)
    (hfl : u.fraction.length = sp.f + 1) (hel : u.exponent.length = sp.e)
    (hb : HasBelow.below (P.next s) u) (hw : WF sp src)
    (hd : max sp.e (addressBits (max (sp.f + 1) dest) + 1) ≤ sizeTBits) :
    Encodes P s (toIntegerFrom P u dest signed s) (fun _ => True)
      (fun σ r => UnpackSpec sp σ src u → r.length = dest ∧
        (toNat σ r : Int) = toIntegerSpec sp dest signed (decodeBv sp σ src)) := by
  unfold toIntegerFrom
  by_cases hc : dest > u.fraction.length
  · simp only [hc, ite_true]
    have hk : sp.f + 1 + (dest - u.fraction.length) = max (sp.f + 1) dest := by omega
    refine toIntegerShift_enc P sp u src _ dest signed (dest - u.fraction.length) hel hb
      (Bv.below_append.mpr ⟨below_zeros_u _ _, hb.2.2.2.2.1⟩) ?_ hk ?_ ?_ hw
    · simp [zeros]; omega
    · intro σ
      rw [toNat_append, toNat_zeros]; simp [zeros, Nat.mul_comm]
    · rw [hk]; exact hd
  · simp only [hc, ite_false]
    have hk : sp.f + 1 + 0 = max (sp.f + 1) dest := by omega
    refine toIntegerShift_enc P sp u src _ dest signed 0 hel hb hb.2.2.2.2.1 ?_ hk ?_ ?_ hw
    · omega
    · intro σ; simp
    · rw [hk]; exact hd

/-- `to_integer`: the value truncated toward zero, modulo `2^dest_width`;
see `toIntegerSpec`.  The hypothesis `hd` says that the shift distance of
the barrel shifter has at most `64` bits, so that it does not wrap in
`std::size_t` (`e ≤ 64` and `dest_width < 2^62`, say). -/
theorem toInteger_enc {s : P.St} {src : Bv} (dest : Nat) (signed : Bool) (hw : WF sp src)
    (hb : HasBelow.below (P.next s) src)
    (hd : max sp.e (addressBits (max (sp.f + 1) dest) + 1) ≤ sizeTBits) :
    Encodes P s (toInteger P sp src dest signed s) (fun _ => True)
      (fun σ r => r.length = dest ∧
        (toNat σ r : Int) = toIntegerSpec sp dest signed (decodeBv sp σ src)) := by
  unfold toInteger
  refine Encodes.bind (unpack_enc P sp hw hb) fun l1 b1 => ?_
  refine (toIntegerFrom_enc P sp _ src dest signed (unpack_fraction_length P sp hw s)
    (unpack_exponent_length P sp hw s) b1 hw hd).mono ?_
  intro σ _ h hspec
  exact h hspec

end Floatbv
