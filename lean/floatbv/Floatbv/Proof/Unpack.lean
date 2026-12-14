/-
Module: `unpack` computes the classification and the value of its argument

`unpack_enc`: for a pattern of `f + e + 1` bits, the flags of the unpacked
float are the classification of the decoded value (NaN, infinity, zero);
the fraction is the fraction field with the hidden bit on top, set iff the
pattern is normal; the exponent is the unbiased exponent, in `e` bits, and
for finite patterns `UnpackSpec.value` says that the unpacked float denotes
the decoded value.  This is what every arithmetic operation builds on.
-/

import Floatbv.Spec.Unpacked
import Floatbv.Proof.Fields

namespace Floatbv

open Flattening

variable (P : PropIface) (sp : FSpec)

/-- `toInt` of a vector whose residue and range are known. -/
theorem toInt_of_emod (σ : Asg) (r : Bv) (n : Nat) (hl : r.length = n + 1) (x : Int)
    (hm : x % (2 : Int) ^ (n + 1) = toNat σ r) (hlo : -(2 : Int) ^ n ≤ x)
    (hhi : x < (2 : Int) ^ n) : toInt σ r = x := by
  obtain ⟨L, m, rfl⟩ := concat_of_ne_nil (show r ≠ [] by intro h; subst h; simp at hl)
  have hL : L.length = n := by simp at hl; omega
  have hm' : x % (2 : Int) ^ (L.length + 1) = val (bits σ (L ++ [m])) := by
    rw [hL]; exact hm
  have := sval_unique (bs := bits σ L) (b := m.eval σ) (x := x) (by simpa [toNat] using hm')
    (by rw [length_bits, hL]; exact hlo) (by rw [length_bits, hL]; exact hhi)
  simpa [toInt, hL] using this

/-- The signed value of the exponent `unpack` returns, as a function of the
exponent field `E`: `1 - bias` for zeros and subnormals, `E - bias` for
normal patterns, and `-2^(e-1)` for infinities and NaNs (`maxExp - bias =
2^(e-1)` does not fit in a signed `e`-bit number). -/
def expVal (E : Nat) : Int :=
  if E = 0 then 1 - (sp.bias : Int) else
  if E = sp.maxExp then -(2 : Int) ^ (sp.e - 1) else (E : Int) - sp.bias

/-- What `unpack` produces, for the pattern `src`. -/
structure UnpackSpec (σ : Asg) (src : Bv) (u : UFloat) : Prop where
  fraction_length : u.fraction.length = sp.f + 1
  exponent_length : u.exponent.length = sp.e
  sign : u.sign.eval σ = signField (bits σ src)
  nan : u.NaN.eval σ = (decodeBv sp σ src).isNaN
  inf : u.infinity.eval σ = (decodeBv sp σ src).isInf
  zero : u.zero.eval σ = (decodeBv sp σ src).isZero
  /-- The hidden bit is set iff the pattern is normal. -/
  hidden : (signBit u.fraction).eval σ =
    decide (expField sp (bits σ src) ≠ 0 ∧ expField sp (bits σ src) ≠ sp.maxExp)
  /-- The fraction field, with the hidden bit on top. -/
  fraction_val : toNat σ u.fraction = fracField sp (bits σ src) +
    2 ^ sp.f * (decide (expField sp (bits σ src) ≠ 0 ∧
      expField sp (bits σ src) ≠ sp.maxExp)).toNat
  /-- The unbiased exponent: `1 - bias` for subnormals, `E - bias` for
  normal patterns, and negative for infinities and NaNs. -/
  exponent_val : toInt σ u.exponent = expVal sp (expField sp (bits σ src))
  /-- The unpacked float denotes the decoded value. -/
  value : XVal.Same (ufVal σ u) ((decodeBv sp σ src).toX sp)

theorem getExponent_eq (src : Bv) (h : WF sp src) : getExponent sp src = expBits sp src := by
  unfold getExponent expBits extract WF FSpec.width at *
  have := sp.he
  rw [List.drop_take]
  congr 1
  omega

theorem getFraction_eq (src : Bv) : getFraction sp src = src.take sp.f := by
  unfold getFraction extract
  have : sp.f - 1 + 1 = sp.f := by have := sp.hf; omega
  simp [this]

theorem bias_lt (sp : FSpec) : sp.bias < 2 ^ (sp.e - 1) := by
  unfold FSpec.bias; have := two_pow_pos (sp.e - 1); omega

theorem two_pow_e (sp : FSpec) : 2 ^ sp.e = 2 * 2 ^ (sp.e - 1) := by
  have := sp.he
  rw [← Nat.pow_succ']; congr 1; omega

/-- `sub_bias` -/
theorem subBias_enc {s : P.St} {expo : Bv} (hl : expo.length = sp.e)
    (hb : HasBelow.below (P.next s) expo) :
    Encodes P s (subBias P sp expo s) (fun _ => True)
      (fun σ r => r.length = sp.e ∧
        (toNat σ r : Int) = ((toNat σ expo : Int) - sp.bias) % (2 : Int) ^ sp.e) := by
  unfold subBias
  have hl' : expo.length = (buildConstant (sp.bias : Int) sp.e).length := by
    rw [length_buildConstant, hl]
  refine (addSub_enc P true hl' hb (below_buildConstant _ _ _)).mono fun σ _ ⟨h1, h2⟩ => ?_
  refine ⟨by rw [h1, hl], ?_⟩
  rw [h2, hl, toNat_buildConstant_int]
  have h3 : (sp.bias : Int) % (2 : Int) ^ sp.e = sp.bias := by
    apply Int.emod_eq_of_lt (by omega)
    have := bias_lt sp
    have h4 := two_pow_e sp
    have h5 : ((2 ^ sp.e : Nat) : Int) = (2 : Int) ^ sp.e := by push_cast; rfl
    rw [← h5]; exact_mod_cast (by omega : sp.bias < 2 ^ sp.e)
  rw [h3]; simp only [ite_true]; congr 1

theorem unpack_value (σ : Asg) (u : UFloat) (src : Bv)
    (hfl : u.fraction.length = sp.f + 1)
    (hnan : u.NaN.eval σ = (decodeBv sp σ src).isNaN)
    (hinf : u.infinity.eval σ = (decodeBv sp σ src).isInf)
    (hsg : u.sign.eval σ = signField (bits σ src))
    (hfv : toNat σ u.fraction = fracField sp (bits σ src) +
      2 ^ sp.f * (decide (expField sp (bits σ src) ≠ 0 ∧
        expField sp (bits σ src) ≠ sp.maxExp)).toNat)
    (hex : toInt σ u.exponent = expVal sp (expField sp (bits σ src))) :
    XVal.Same (ufVal σ u) ((decodeBv sp σ src).toX sp) := by
  unfold decodeBv decode at hnan hinf ⊢
  dsimp only at hnan hinf ⊢
  generalize expField sp (bits σ src) = E at *
  generalize fracField sp (bits σ src) = F at *
  generalize signField (bits σ src) = S at *
  unfold ufVal
  by_cases h1 : E = sp.maxExp
  · by_cases h2 : F = 0
    · simp [h1, h2, FVal.isNaN, FVal.isInf] at hnan hinf
      simp [hnan, hinf, h1, h2, hsg, FVal.toX, XVal.Same]
    · simp [h1, h2, FVal.isNaN, FVal.isInf] at hnan hinf
      simp [hnan, h1, h2, FVal.toX, XVal.Same]
  · simp only [h1, ite_false, FVal.isNaN, FVal.isInf] at hnan hinf
    have hex' : toInt σ u.exponent = (if E = 0 then 1 else (E : Int)) - sp.bias := by
      rw [hex]; unfold expVal; by_cases h0 : E = 0 <;> simp [h0, h1]
    simp only [hnan, hinf, hsg, ite_false, h1, FVal.toX, XVal.Same, hfl]
    refine ⟨rfl, ?_⟩
    have hq : FSpec.qmin sp = 1 - (sp.bias : Int) - sp.f := rfl
    by_cases h0 : E = 0
    · subst h0
      simp only [ne_eq, not_true_eq_false, false_and, decide_false, Bool.toNat_false,
        Nat.mul_zero, Nat.add_zero] at hfv
      simp only [ite_true] at hex'
      rw [hfv, hex', hq]
      unfold scaledMag
      simp only [ite_true]
      have e1 : (1 - (sp.bias : Int) - (((sp.f + 1 : Nat) : Int) - 1)) = 1 - sp.bias - sp.f := by
        push_cast; omega
      rw [e1]
    · simp only [h0, ite_false] at hex'
      have hfv' : toNat σ u.fraction = 2 ^ sp.f + F := by
        rw [hfv]; simp [h0, h1]; omega
      have e1 : (toInt σ u.exponent - (((sp.f + 1 : Nat) : Int) - 1) -
          min (toInt σ u.exponent - (((sp.f + 1 : Nat) : Int) - 1)) sp.qmin).toNat = E - 1 := by
        rw [hex', hq]; push_cast; omega
      have e2 : (sp.qmin - min (toInt σ u.exponent - (((sp.f + 1 : Nat) : Int) - 1))
          sp.qmin).toNat = 0 := by
        rw [hex', hq]; push_cast; omega
      rw [e1, e2, hfv']
      unfold scaledMag
      rw [ite_neg' h0]
      simp

/-- The unbiased exponent `unpack` selects. -/
theorem exp_final (σ : Asg) (c : Lit) (r sb : Bv) (E : Nat) (hE : E < 2 ^ sp.e)
    (hr : r.length = sp.e)
    (eSel : bits σ r = if c.eval σ then bits σ (buildConstant (1 - (sp.bias : Int)) sp.e)
      else bits σ sb)
    (eSub : (toNat σ sb : Int) = ((E : Int) - sp.bias) % (2 : Int) ^ sp.e)
    (eDen : c.eval σ = decide (E = 0)) :
    toInt σ r = expVal sp E := by
  obtain ⟨n, hn⟩ : ∃ n, sp.e = n + 1 := ⟨sp.e - 1, by have := sp.he; omega⟩
  have hbias : (sp.bias : Int) + 1 = (2 : Int) ^ n := by
    have : sp.bias + 1 = 2 ^ n := by
      unfold FSpec.bias; rw [hn]; have := two_pow_pos n; simp; omega
    exact_mod_cast this
  have hmax : (sp.maxExp : Int) + 1 = 2 * (2 : Int) ^ n := by
    have : sp.maxExp + 1 = 2 * 2 ^ n := by
      unfold FSpec.maxExp; rw [hn, Nat.pow_succ]; have := two_pow_pos n; omega
    exact_mod_cast this
  have hE' : (E : Int) < 2 * (2 : Int) ^ n := by
    have : E < 2 * 2 ^ n := by rw [hn, Nat.pow_succ] at hE; omega
    exact_mod_cast this
  have hr' : r.length = n + 1 := by rw [hr, hn]
  have hpos : (2 : Int) ≤ (2 : Int) ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by have := sp.he; omega)
    exact_mod_cast this
  have hnr := select_toNat (σ := σ) (c := c) (a := buildConstant (1 - (sp.bias : Int)) sp.e)
    (b := sb) (r := r) eSel
  have hM : (2 : Int) ^ sp.e = (2 : Int) ^ (n + 1) := by rw [hn]
  have hen : sp.e - 1 = n := by omega
  unfold expVal
  rw [hen]
  by_cases h0 : E = 0
  · subst h0
    simp only [decide_true] at eDen
    rw [eDen] at hnr
    simp only [ite_true] at hnr
    have hc := toNat_buildConstant_int σ (1 - (sp.bias : Int)) sp.e
    rw [← hnr, hM] at hc
    have := toInt_of_emod σ r n hr' (1 - sp.bias) hc.symm
      (by generalize (2 : Int) ^ n = H at hbias hpos ⊢; omega)
      (by generalize (2 : Int) ^ n = H at hbias hpos ⊢; omega)
    simpa using this
  · have hd : decide (E = 0) = false := by simp [h0]
    rw [hd] at eDen
    rw [eDen] at hnr
    simp only [Bool.false_eq_true, ite_false] at hnr
    rw [← hnr, hM] at eSub
    simp only [h0, ite_false]
    by_cases h1 : E = sp.maxExp
    · simp only [h1, ite_true]
      have hEi : (E : Int) = sp.maxExp := by exact_mod_cast h1
      have := toInt_of_emod σ r n hr' (-(2 : Int) ^ n) (by
          rw [eSub, hEi]
          have hp : (2 : Int) ^ (n + 1) = 2 * (2 : Int) ^ n := by rw [Int.pow_succ]; omega
          rw [hp]
          generalize (2 : Int) ^ n = H at hbias hpos hmax ⊢
          have e1 : (sp.maxExp : Int) - sp.bias = H := by omega
          rw [e1]
          exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨-1, by omega⟩))
        (by omega) (by generalize (2 : Int) ^ n = H at hpos ⊢; omega)
      exact this
    · simp only [h1, ite_false]
      have := toInt_of_emod σ r n hr' (E - sp.bias) eSub.symm
        (by have : 1 ≤ E := by omega
            generalize (2 : Int) ^ n = H at hbias hpos hmax hE' ⊢
            have : (E : Int) ≠ sp.maxExp := by exact_mod_cast h1
            omega)
        (by generalize (2 : Int) ^ n = H at hbias hpos hmax hE' ⊢
            have : (E : Int) ≠ sp.maxExp := by exact_mod_cast h1
            omega)
      exact this

theorem length_subBias {expo : Bv} (hl : expo.length = sp.e) (s : P.St) :
    (subBias P sp expo s).1.length = sp.e := by
  unfold subBias sub
  rw [addSub_length P _ _ true s (by rw [length_buildConstant, hl]), hl]

/-- The unpacked fraction has `f + 1` bits. -/
theorem unpack_fraction_length {src : Bv} (hw : WF sp src) (s : P.St) :
    (unpack P sp src s).1.fraction.length = sp.f + 1 := by
  unfold unpack
  simp [getFraction_eq, length_take_f sp src hw]

/-- The unpacked exponent has `e` bits. -/
theorem unpack_exponent_length {src : Bv} (hw : WF sp src) (s : P.St) :
    (unpack P sp src s).1.exponent.length = sp.e := by
  unfold unpack
  have hexpl : (getExponent sp src).length = sp.e := by
    rw [getExponent_eq sp src hw]; exact length_expBits sp src hw
  simp only []
  rw [select_length P _ _ _ _ (by rw [length_buildConstant, length_subBias P sp hexpl])]
  exact length_buildConstant _ _

/-- `unpack`. -/
theorem unpack_enc {s : P.St} {src : Bv} (hw : WF sp src)
    (hb : HasBelow.below (P.next s) src) :
    Encodes P s (unpack P sp src s) (fun _ => True)
      (fun σ u => UnpackSpec sp σ src u) := by
  have hne := WF.ne_nil sp hw
  have hexpl : (getExponent sp src).length = sp.e := by
    rw [getExponent_eq sp src hw]; exact length_expBits sp src hw
  have hexpb : ∀ n, HasBelow.below n src → HasBelow.below n (getExponent sp src) := by
    intro n h; rw [getExponent_eq sp src hw]; exact below_expBits sp h
  have hsg := below_fSignBit hb
  unfold unpack
  refine Encodes.bind (fIsNormal_enc P sp hw hb) fun l1 b1 => ?_
  have hlb : ∀ s', (subBias P sp (getExponent sp src) s').1.length = sp.e :=
    fun s' => length_subBias P sp hexpl s'
  refine Encodes.bind (isZero_enc P (hexpb _ (HasBelow.mono l1 hb))) fun l2 b2 => ?_
  refine Encodes.bind (subBias_enc P sp hexpl (hexpb _ (HasBelow.mono (Nat.le_trans l1 l2) hb)))
    fun l3 b3 => ?_
  refine Encodes.bind (select_enc P _ (buildConstant (1 - (sp.bias : Int)) sp.e) _ _ (by rw [length_buildConstant, hlb]) (b2.mono l3)
    (below_buildConstant _ _ _) b3) fun l4 b4 => ?_
  have hb4 := HasBelow.mono (Nat.le_trans l2 (Nat.le_trans l3 l4)) (HasBelow.mono l1 hb)
  refine Encodes.bind (fIsInfinity_enc P sp hw hb4) fun l5 b5 => ?_
  refine Encodes.bind (fIsZero_enc P sp hw (HasBelow.mono l5 hb4)) fun l6 b6 => ?_
  have hN := fIsNaN_enc P sp hw (HasBelow.mono l6 (HasBelow.mono l5 hb4))
  refine hN.post ?_ ?_
  · have l7 := hN.next_le
    refine ⟨Lit.Below.mono (by omega) hsg, b5.mono (by omega), b6.mono (by omega), hN.below, ?_, ?_⟩
    · rw [getFraction_eq]
      exact Bv.below_append.mpr ⟨HasBelow.mono (by omega) (below_take hb),
        Bv.below_cons.mpr ⟨b1.mono (by omega), Bv.below_nil _⟩⟩
    · exact HasBelow.mono (by omega) b4
  · intro σ _ eN eZ eI eSel eSub eDen eHid
    have hfl : (getFraction sp src ++ [(fIsNormal P sp src s).1]).length = sp.f + 1 := by
      rw [getFraction_eq]; simp [length_take_f sp src hw]
    have hfv : toNat σ (getFraction sp src ++ [(fIsNormal P sp src s).1]) =
        fracField sp (bits σ src) + 2 ^ sp.f * (decide (expField sp (bits σ src) ≠ 0 ∧
          expField sp (bits σ src) ≠ sp.maxExp)).toNat := by
      rw [getFraction_eq, toNat_append, length_take_f sp src hw, ← fracField_eq]
      simp [eHid]
    have hsgn := signField_eq σ src hne
    have hEfield : toNat σ (getExponent sp src) = expField sp (bits σ src) := by
      rw [getExponent_eq sp src hw, expField_eq]
    have hexpv := exp_final sp σ _ _ _ (expField sp (bits σ src)) (expField_lt sp σ src hw)
        (by rw [eSel.1, length_buildConstant]) eSel.2
        (by have := eSub.2; rw [hEfield] at this; exact this)
        (by rw [eDen, hEfield])
    refine ⟨hfl, eSel.1.trans (by rw [length_buildConstant]), hsgn.symm, eN, eI, eZ, ?_, hfv, hexpv, ?_⟩
    · simp only [signBit_concat]; exact eHid
    · exact unpack_value sp σ _ src hfl eN eI hsgn.symm hfv hexpv

end Floatbv
