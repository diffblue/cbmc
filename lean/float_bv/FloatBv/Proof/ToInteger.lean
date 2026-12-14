/-
Module: `to_integer` of `float_bvt` truncates

For a finite operand whose integer part `T` fits the destination width,
`to_integer` returns `T` (unsigned), or `T` negated if the operand is
negative and the destination signed, modulo `2^dest_width`.  NaN and
infinity have an unspecified result (undefined behaviour in C).  The
rounding-mode operand is not consulted by the C++: the specification is
round-toward-zero, which is what C requires.
-/

import FloatBv.Impl.ToInteger
import FloatBv.Proof.Unpack
import FloatBv.Spec.Integral

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

theorem addressBitsLoop_spec (size fuel r x : Nat) (hx : x = 2 ^ r) (hf : size ≤ fuel + x) :
    size ≤ 2 ^ addressBitsLoop size fuel r x := by
  induction fuel generalizing r x with
  | zero => simp only [addressBitsLoop]; omega
  | succ fuel ih =>
    simp only [addressBitsLoop]
    by_cases h : x < size
    · simp only [h, ite_true]
      have hp := Nat.two_pow_pos r
      exact ih (r + 1) (2 * x) (by rw [Nat.pow_succ', hx]) (by omega)
    · simp only [h, ite_false]; omega

/-- `address_bits(size)` is at least `log2(size)`, the `INVARIANT` of the C++. -/
theorem addressBits_spec (size : Nat) : size ≤ 2 ^ addressBits size :=
  addressBitsLoop_spec size size 1 2 rfl (by omega)

/-- The shift of the fraction, for a non-negative exponent `n`, is the integer
part of the value. -/
theorem shift_core (f pad F' D n : Nat) (hF : F' < 2 ^ (f + 1)) (hn : 1 ≤ n → 2 ^ f ≤ F')
    (hnD : n < 2 ^ D) (hW : f + 1 + pad ≤ 2 ^ D)
    (hT : floorMag F' ((n : Int) - f) < 2 ^ (f + 1 + pad)) :
    F' * 2 ^ pad / 2 ^ ((f + pad + (2 ^ D - n)) % 2 ^ D) = floorMag F' ((n : Int) - f) := by
  by_cases hA : n ≤ f + pad
  · have hd : (f + pad + (2 ^ D - n)) % 2 ^ D = f + pad - n := by
      have : f + pad + (2 ^ D - n) = (f + pad - n) + 2 ^ D := by omega
      rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    rw [hd]
    by_cases hB : n ≤ f
    · by_cases hnf : n = f
      · subst hnf
        have : floorMag F' ((n : Int) - n) = F' := by simp [floorMag]
        rw [this, show n + pad - n = pad by omega]
        exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)
      · have e1 : floorMag F' ((n : Int) - f) = F' / 2 ^ (f - n) := by
          unfold floorMag
          have : ¬ (0 ≤ (n : Int) - f) := by omega
          simp only [this, ite_false]
          have : (-((n : Int) - f)).toNat = f - n := by omega
          rw [this]
        rw [e1, show f + pad - n = pad + (f - n) by omega, Nat.pow_add, Nat.mul_comm F' (2 ^ pad),
          Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]
    · have e1 : floorMag F' ((n : Int) - f) = F' * 2 ^ (n - f) := by
        unfold floorMag
        have : 0 ≤ (n : Int) - f := by omega
        simp only [this, ite_true]
        have : ((n : Int) - f).toNat = n - f := by omega
        rw [this]
      have e2 : 2 ^ pad = 2 ^ (f + pad - n) * 2 ^ (n - f) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [e1, e2, Nat.mul_comm (2 ^ (f + pad - n)), ← Nat.mul_assoc,
        Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  · exfalso
    have hn1 := hn (by omega)
    have e1 : floorMag F' ((n : Int) - f) = F' * 2 ^ (n - f) := by
      unfold floorMag
      have : 0 ≤ (n : Int) - f := by omega
      simp only [this, ite_true]
      have : ((n : Int) - f).toNat = n - f := by omega
      rw [this]
    rw [e1] at hT
    have h1 : 2 ^ f * 2 ^ (n - f) ≤ F' * 2 ^ (n - f) := Nat.mul_le_mul_right _ hn1
    have h2 : 2 ^ f * 2 ^ (n - f) = 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
    have h3 : 2 ^ (f + 1 + pad) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem sub_wf (a b : BV) : (a.sub b).Wf := by
  unfold BV.Wf BV.sub; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem unpack_exponent_wf (x : BV) : (unpack sp x).exponent.Wf := by
  unfold unpack
  simp only []
  split
  · exact BV.wf_ofInt _ _
  · unfold subBias; exact sub_wf _ _

theorem isNeg_iff (a : BV) (wf : a.Wf) : a.isNeg = true ↔ a.toInt < 0 := by
  unfold BV.toInt
  have hlt : (a.v : Int) < (2 : Int) ^ a.w := by
    have h : a.v < 2 ^ a.w := wf
    have e : ((2 ^ a.w : Nat) : Int) = (2 : Int) ^ a.w := by push_cast; rfl
    rw [← e]; exact Int.ofNat_lt.mpr h
  by_cases h : a.isNeg = true
  · simp only [h, ite_true, true_iff]; omega
  · have h' : a.isNeg = false := by simpa using h
    simp only [h', Bool.false_eq_true, ite_false, false_iff]; omega

theorem toInt_nonneg (a : BV) (h : a.isNeg = false) : a.toInt = a.v := by
  unfold BV.toInt; simp [h]

theorem toIntegerMag_spec (u : UFloat) (hfw : u.fraction.w = sp.f + 1)
    (hfwf : u.fraction.v < 2 ^ (sp.f + 1)) (hew : u.exponent.w = sp.e) (hewf : u.exponent.Wf)
    (hnorm : 1 ≤ u.exponent.toInt → 2 ^ sp.f ≤ u.fraction.v) (dw : Nat)
    (T : Nat) (hT : T = floorMag u.fraction.v (u.exponent.toInt - sp.f)) (hTdw : T < 2 ^ dw) :
    toIntegerMag sp u dw = ⟨dw, T⟩ := by
  obtain ⟨sg, inf, z, nan, ⟨fw, fv⟩, ⟨ew, ev⟩⟩ := u
  simp only [] at hfw hfwf hew hewf hnorm hT ⊢
  subst hfw hew
  unfold toIntegerMag
  simp only []
  -- the zero-padded fraction
  obtain ⟨pad, hpad, hWdw⟩ : ∃ pad, (if dw > sp.f + 1 then
        BV.concat { w := sp.f + 1, v := fv } { w := dw - (sp.f + 1), v := 0 }
      else { w := sp.f + 1, v := fv }) = ⟨sp.f + 1 + pad, fv * 2 ^ pad⟩ ∧ dw ≤ sp.f + 1 + pad := by
    by_cases h : dw > sp.f + 1
    · refine ⟨dw - (sp.f + 1), ?_, by omega⟩
      simp only [h, ite_true, BV.concat]
      simp
    · exact ⟨0, by simp [h], by omega⟩
  rw [hpad]
  simp only []
  have hW := addressBits_spec (sp.f + 1 + pad)
  generalize hD : max sp.e (addressBits (sp.f + 1 + pad) + 1) = D
  have hD1 : sp.e ≤ D := by omega
  have hD2 : addressBits (sp.f + 1 + pad) + 1 ≤ D := by omega
  have hp2 : 2 ^ (addressBits (sp.f + 1 + pad) + 1) ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) hD2
  have hp3 : 2 ^ sp.e ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) hD1
  have hp4 : 2 ^ (addressBits (sp.f + 1 + pad) + 1) = 2 * 2 ^ addressBits (sp.f + 1 + pad) := by
    rw [Nat.pow_succ']
  have hWD : sp.f + 1 + pad ≤ 2 ^ D := by omega
  have hwf : ev < 2 ^ sp.e := hewf
  have hevD : ev < 2 ^ D := by omega
  have hTW : T < 2 ^ (sp.f + 1 + pad) :=
    Nat.lt_of_lt_of_le hTdw (Nat.pow_le_pow_right (by decide) hWdw)
  by_cases hneg : ({ w := sp.e, v := ev } : BV).isNeg = true
  · -- negative exponent: the value is below one
    have hlt := (isNeg_iff _ hewf).mp hneg
    have hT0 : T = 0 := by
      rw [hT]; unfold floorMag
      have : ¬ (0 ≤ ({ w := sp.e, v := ev } : BV).toInt - sp.f) := by omega
      simp only [this, ite_false]
      apply Nat.div_eq_of_lt
      have : (sp.f + 1 : Nat) ≤ (-(({ w := sp.e, v := ev } : BV).toInt - sp.f)).toNat := by omega
      exact Nat.lt_of_lt_of_le hfwf (Nat.pow_le_pow_right (by decide) this)
    subst hT0
    simp only [BV.sign, hneg, ite_true, BV.ofNat, Nat.zero_mod]
    unfold BV.resize
    have : dw ≤ sp.f + 1 + pad := hWdw
    simp [this]
  · have hn' : ({ w := sp.e, v := ev } : BV).isNeg = false := by simpa using hneg
    have hti := toInt_nonneg _ hn'
    simp only [] at hti
    rw [hti] at hnorm hT
    have hres : BV.resize true { w := sp.e, v := ev } D = ⟨D, ev⟩ := by
      unfold BV.resize
      split
      · simp only [BV.mk.injEq, true_and]
        have : D ≤ sp.e := by assumption
        exact Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (show 0 < 2 by decide) this; omega)
      · simp [hn']
    have hsub : ((BV.ofNat D (sp.f + 1 + pad - 1)).sub ⟨D, ev⟩).v =
        (sp.f + pad + (2 ^ D - ev)) % 2 ^ D := by
      unfold BV.sub BV.ofNat
      simp only []
      rw [Nat.mod_eq_of_lt (show sp.f + 1 + pad - 1 < 2 ^ D by omega), Nat.mod_eq_of_lt hevD]
      congr 2; omega
    simp only [BV.sign, hn', Bool.false_eq_true, ite_false]
    rw [hres, hsub]
    have hT' : floorMag fv ((ev : Int) - sp.f) < 2 ^ (sp.f + 1 + pad) := by
      rw [← hT]; exact hTW
    have core := shift_core sp.f pad fv D ev hfwf (fun h => hnorm (by omega)) hevD (by omega) hT'
    unfold BV.lshr BV.resize
    simp only [hWdw, ite_true]
    rw [core, ← hT, Nat.mod_eq_of_lt hTdw]

/-- `to_integer` of a finite value whose integer part `T = ⌊|x|⌋` fits `dw`
bits: `T` for an unsigned destination, `-T` (modulo `2^dw`) for a negative
operand and a signed one.  The sign of the operand is ignored for an
unsigned destination ("It's unclear what the behaviour ... shall be"). -/
theorem toInteger_spec (src : BV) (hx : src.w = sp.width) (dw : Nat) (isSigned : Bool)
    (s : Bool) (N : Nat) (hdec : dec sp src = FVal.fin s N)
    (hT : floorMag N sp.qmin < 2 ^ dw) :
    (toInteger sp src dw isSigned).w = dw ∧
    (toInteger sp src dw isSigned).v =
      if isSigned && s then (2 ^ dw - floorMag N sp.qmin) % 2 ^ dw else floorMag N sp.qmin := by
  obtain ⟨k, hsg, hfw, hflt, hN, hex, hnorm⟩ := unpack_fin sp src hx s N hdec
  have hew := (unpack_widths sp src).2
  have hewf := unpack_exponent_wf sp src
  have hTe : floorMag N sp.qmin =
      floorMag (unpack sp src).fraction.v ((unpack sp src).exponent.toInt - sp.f) := by
    rw [hN, floorMag_shift]
    congr 1; omega
  have hmag := toIntegerMag_spec sp (unpack sp src) hfw hflt hew hewf hnorm dw (floorMag N sp.qmin) hTe hT
  unfold toInteger toIntegerOf
  rw [hmag, hsg]
  have hmod : floorMag N sp.qmin % 2 ^ dw = floorMag N sp.qmin := Nat.mod_eq_of_lt hT
  cases isSigned <;> cases s <;> simp [BV.neg, hmod]

end FloatBv
