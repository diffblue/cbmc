/-
Module: `mul` of `float_bvt` is IEEE multiplication

For operands `x`, `y` of `spec.width()` bits and mode literals that denote
`rm`, `mul` returns the pattern that decodes to the IEEE 754 rounding of
the exact product of the values `x` and `y` denote (§7.2: NaN operands and
`0 * inf` give NaN; §6.1: an infinity times a non-zero value is an
infinity; §6.3: the sign is the exclusive or of the signs, also for zero
results; otherwise the exact product is rounded, §4.3).  The rounding is
`roundValC` of `rounder_spec`, so under round-to-away an overflow gives the
largest finite value (finding G1).

The unpacked fractions have `f + 1` bits and the product is formed at
`2f + 2` bits, so the multiplication cannot wrap; the exponent sum is
formed at `e + 2` bits, so it cannot wrap either.  The hypothesis
`f ≤ 2^e` (every IEEE format, `binary16` to `binary128`, `bfloat16`, ...)
is what `rounder_spec` needs of the exponent width (`hfit`); see finding O5
in `AUDIT.md` for what happens without it.
-/

import FloatBv.Impl.Mul
import FloatBv.Proof.MulScale

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

/-- The exact product of two exact values (IEEE 754 §6.1, §6.3, §7.2), with
`fin _ 0 _` a zero: NaN if an operand is NaN or for `0 * inf`, an infinity
if an operand is one, `(-1)^(s xor t) * (M * M') * 2^(X + X')` otherwise. -/
def mulX : XVal → XVal → XVal
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf s, .inf t => .inf (s != t)
  | .inf s, .fin t M _ => if M = 0 then .nan else .inf (s != t)
  | .fin s M _, .inf t => if M = 0 then .nan else .inf (s != t)
  | .fin s M X, .fin t M' X' => .fin (s != t) (M * M') (X + X')

/-- The sum of two exponents, as `mul` computes it, is the sum. -/
theorem mul_exp_toInt (a b : BV) (k : Nat) (ha : a.w = k + 1) (hb : b.w = k + 1)
    (wa : a.Wf) (wb : b.Wf) :
    (((a.resize true (k + 3)).add (b.resize true (k + 3))).add (BV.ofInt (k + 3) 1)).w = k + 3 ∧
    (((a.resize true (k + 3)).add (b.resize true (k + 3))).add (BV.ofInt (k + 3) 1)).Wf ∧
    (((a.resize true (k + 3)).add (b.resize true (k + 3))).add (BV.ofInt (k + 3) 1)).toInt =
      a.toInt + b.toInt + 1 := by
  obtain ⟨a1, a2, a3⟩ := resize_toInt a (k + 3) (by omega) (by omega) wa
  obtain ⟨b1, b2, b3⟩ := resize_toInt b (k + 3) (by omega) (by omega) wb
  have ra := toInt_range k a ha wa
  have rb := toInt_range k b hb wb
  have hp : (2 : Int) ^ (k + 1) = 2 * 2 ^ k := by rw [Int.pow_succ]; omega
  have hp2 : (2 : Int) ^ (k + 2) = 4 * 2 ^ k := by
    rw [Int.pow_succ, Int.pow_succ]; omega
  have hlo1 : -(2 ^ (k + 2) : Int) ≤ a.toInt + b.toInt := by omega
  have hhi1 : a.toInt + b.toInt < 2 ^ (k + 2) := by omega
  obtain ⟨s1, s2⟩ := toInt_add (k + 2) (a.resize true (k + 3)) (b.resize true (k + 3))
    (by omega) (a.toInt + b.toInt) (by rw [a1, b1]) (by rw [a2, b2]) hlo1 hhi1
  have hk0 : (0 : Int) < 2 ^ k := by exact_mod_cast Nat.two_pow_pos k
  have hone : (BV.ofInt (k + 3) 1).toInt = 1 :=
    toInt_ofInt (k + 2) 1 (by omega) (by omega)
  have hw1 : ((a.resize true (k + 3)).add (b.resize true (k + 3))).w = k + 3 := by
    rw [s2]; exact a2
  have hlo2 : -(2 ^ (k + 2) : Int) ≤ a.toInt + b.toInt + 1 := by omega
  have hhi2 : a.toInt + b.toInt + 1 < 2 ^ (k + 2) := by omega
  obtain ⟨t1, t2⟩ := toInt_add (k + 2) ((a.resize true (k + 3)).add (b.resize true (k + 3)))
    (BV.ofInt (k + 3) 1) (by omega) (a.toInt + b.toInt + 1) (by rw [s1, hone])
    (by rw [hw1]; rfl) hlo2 hhi2
  refine ⟨?_, ?_, t1⟩
  · rw [t2]; exact hw1
  · unfold BV.Wf BV.add; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- `roundValC` only looks at the scaled magnitude. -/
theorem mul_roundValC_fin (rm : RM) (s : Bool) (M M' : Nat) (X X' : Int)
    (h : roundMag sp rm s M X = roundMag sp rm s M' X') :
    roundValC sp rm (.fin s M X) = roundValC sp rm (.fin s M' X') := by
  unfold roundValC
  simp only [h]

/-- What the flags of `unpack` say about a NaN. -/
theorem mul_unpack_nan (x : BV) (hx : x.w = sp.width) (h : dec sp x = .nan) :
    (unpack sp x).NaN = true := by
  have := (unpack_flags sp x hx).1
  rw [h] at this; exact this

/-- ... and about an infinity. -/
theorem mul_unpack_inf (x : BV) (hx : x.w = sp.width) (s : Bool) (h : dec sp x = .inf s) :
    (unpack sp x).NaN = false ∧ (unpack sp x).infinity = true ∧ (unpack sp x).zero = false ∧
      (unpack sp x).sign = s := by
  obtain ⟨h1, h2, h3, -⟩ := unpack_flags sp x hx
  rw [h] at h1 h2 h3
  have hs := unpack_spec sp x hx
  rw [h] at hs
  unfold ufVal at hs
  simp only [h1, h2, FVal.toX, XVal.Same] at hs
  refine ⟨h1, h2, h3, hs⟩

/-- ... and about a finite value. -/
theorem mul_unpack_fin (x : BV) (hx : x.w = sp.width) (s : Bool) (N : Nat)
    (h : dec sp x = .fin s N) :
    (unpack sp x).NaN = false ∧ (unpack sp x).infinity = false ∧
      (unpack sp x).zero = decide (N = 0) ∧ ∃ k : Nat, (unpack sp x).sign = s ∧
      (unpack sp x).fraction.w = sp.f + 1 ∧ (unpack sp x).fraction.v < 2 ^ (sp.f + 1) ∧
      N = (unpack sp x).fraction.v * 2 ^ k ∧
      (unpack sp x).exponent.toInt = sp.qmin + sp.f + k := by
  obtain ⟨h1, h2, h3, -⟩ := unpack_flags sp x hx
  rw [h] at h1 h2 h3
  obtain ⟨k, a1, a2, a3, a4, a5, -⟩ := unpack_fin sp x hx s N h
  refine ⟨h1, h2, ?_, k, a1, a2, a3, a4, a5⟩
  rw [h3]; cases N <;> simp [FVal.isZero]

theorem mul_val (x y : BV) (hx : x.w = sp.width) (hy : y.w = sp.width) (rm : RM)
    (hfw : (mulUnpacked sp x y).fraction.w = 2 * sp.f + 2)
    (hfv : (mulUnpacked sp x y).fraction.v =
      (unpack sp x).fraction.v * (unpack sp y).fraction.v)
    (hex : (mulUnpacked sp x y).exponent.toInt =
      (unpack sp x).exponent.toInt + (unpack sp y).exponent.toInt + 1) :
    roundValC sp rm (ufVal (mulUnpacked sp x y)) =
      roundValC sp rm (mulX ((dec sp x).toX sp) ((dec sp y).toX sp)) := by
  have hnx := dec_isNaN sp x hx
  have hny := dec_isNaN sp y hy
  have fx := mul_unpack_nan sp x hx
  have fy := mul_unpack_nan sp y hy
  have ix := mul_unpack_inf sp x hx
  have iy := mul_unpack_inf sp y hy
  have gx := mul_unpack_fin sp x hx
  have gy := mul_unpack_fin sp y hy
  have hu : mulUnpacked sp x y =
      { sign := (unpack sp x).sign != (unpack sp y).sign
        infinity := (unpack sp x).infinity || (unpack sp y).infinity
        zero := false
        NaN := isnan sp x || isnan sp y || ((unpack sp x).zero && (unpack sp y).infinity) ||
          ((unpack sp y).zero && (unpack sp x).infinity)
        fraction := (mulUnpacked sp x y).fraction
        exponent := (mulUnpacked sp x y).exponent } := rfl
  have hvx : (ufVal (mulUnpacked sp x y)) = ufVal
      { sign := (unpack sp x).sign != (unpack sp y).sign
        infinity := (unpack sp x).infinity || (unpack sp y).infinity
        zero := false
        NaN := isnan sp x || isnan sp y || ((unpack sp x).zero && (unpack sp y).infinity) ||
          ((unpack sp y).zero && (unpack sp x).infinity)
        fraction := (mulUnpacked sp x y).fraction
        exponent := (mulUnpacked sp x y).exponent } := by rw [← hu]
  rw [hvx]
  unfold ufVal
  simp only []
  cases hdx : dec sp x with
  | nan =>
    rw [hdx] at hnx
    have hnx' : isnan sp x = true := by rw [← hnx]; rfl
    simp [hnx', FVal.toX, mulX]
  | inf s =>
    rw [hdx] at hnx
    obtain ⟨a1, a2, a3, a4⟩ := ix s hdx
    have hnx' : isnan sp x = false := by rw [← hnx]; rfl
    cases hdy : dec sp y with
    | nan =>
      rw [hdy] at hny
      have hny' : isnan sp y = true := by rw [← hny]; rfl
      simp [hny', FVal.toX, mulX]
    | inf t =>
      rw [hdy] at hny
      obtain ⟨b1, b2, b3, b4⟩ := iy t hdy
      have hny' : isnan sp y = false := by rw [← hny]; rfl
      simp [hnx', hny', a2, a3, a4, b2, b3, b4, FVal.toX, mulX]
    | fin t N =>
      rw [hdy] at hny
      obtain ⟨b1, b2, b3, k, b4, b5, b6, b7, b8⟩ := gy t N hdy
      have hny' : isnan sp y = false := by rw [← hny]; rfl
      by_cases hN : N = 0
      · simp [hnx', hny', a2, a3, b2, b3, hN, FVal.toX, mulX]
      · simp [hnx', hny', a2, a3, a4, b2, b3, b4, hN, FVal.toX, mulX]
  | fin s N =>
    rw [hdx] at hnx
    obtain ⟨a1, a2, a3, k1, a4, a5, a6, a7, a8⟩ := gx s N hdx
    have hnx' : isnan sp x = false := by rw [← hnx]; rfl
    cases hdy : dec sp y with
    | nan =>
      rw [hdy] at hny
      have hny' : isnan sp y = true := by rw [← hny]; rfl
      simp [hny', FVal.toX, mulX]
    | inf t =>
      rw [hdy] at hny
      obtain ⟨b1, b2, b3, b4⟩ := iy t hdy
      have hny' : isnan sp y = false := by rw [← hny]; rfl
      by_cases hN : N = 0
      · simp [hnx', hny', a2, a3, b2, b3, hN, FVal.toX, mulX]
      · simp [hnx', hny', a2, a3, a4, b2, b3, b4, hN, FVal.toX, mulX]
    | fin t N' =>
      rw [hdy] at hny
      obtain ⟨b1, b2, b3, k2, b4, b5, b6, b7, b8⟩ := gy t N' hdy
      have hny' : isnan sp y = false := by rw [← hny]; rfl
      simp only [hnx', hny', a2, b2, a4, b4,
        Bool.and_false, Bool.or_self, ite_false, FVal.toX, mulX, Bool.false_eq_true]
      apply mul_roundValC_fin
      rw [hfv, a7, b7, show (unpack sp x).fraction.v * 2 ^ k1 * ((unpack sp y).fraction.v * 2 ^ k2)
        = (unpack sp x).fraction.v * (unpack sp y).fraction.v * 2 ^ (k1 + k2) by
          rw [Nat.pow_add]
          calc _ = (unpack sp x).fraction.v * (unpack sp y).fraction.v * (2 ^ k1 * 2 ^ k2) := by
                rw [Nat.mul_mul_mul_comm]
            _ = _ := by rw [Nat.mul_assoc]]
      rw [mul_roundMag_scale]
      congr 1
      rw [hex, a8, b8, hfw]
      push_cast
      omega

/-- The unpacked fraction of any pattern has `f + 1` bits. -/
theorem mul_unpack_fin_lt (x : BV) : (unpack sp x).fraction.v < 2 ^ (sp.f + 1) := by
  have hfrac : (unpack sp x).fraction =
      ⟨1 + sp.f, (isnormal sp x).toNat * 2 ^ sp.f + x.frac sp⟩ := by
    unfold unpack; simp only []; unfold BV.concat; rw [getFraction_eq]; rfl
  rw [hfrac]
  show (isnormal sp x).toNat * 2 ^ sp.f + x.frac sp < 2 ^ (sp.f + 1)
  have hF : x.frac sp < 2 ^ sp.f := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hP : 2 ^ (sp.f + 1) = 2 * 2 ^ sp.f := by rw [Nat.pow_succ']
  have : (isnormal sp x).toNat ≤ 1 := by cases isnormal sp x <;> simp
  have : (isnormal sp x).toNat * 2 ^ sp.f ≤ 2 ^ sp.f := by
    calc _ ≤ 1 * 2 ^ sp.f := Nat.mul_le_mul_right _ this
      _ = _ := Nat.one_mul _
  omega

/-- `mul` multiplies the fractions without wrapping: the product has `2f + 2` bits. -/
theorem mul_fraction (x y : BV) :
    (mulUnpacked sp x y).fraction =
      ⟨(sp.f + 1) * 2, (unpack sp x).fraction.v * (unpack sp y).fraction.v⟩ := by
  have hw := unpack_widths sp x
  have hw' := unpack_widths sp y
  have h1 := mul_unpack_fin_lt sp x
  have h2 := mul_unpack_fin_lt sp y
  have hr : ∀ z : BV, (unpack sp z).fraction.resize false ((sp.f + 1) * 2) =
      ⟨(sp.f + 1) * 2, (unpack sp z).fraction.v⟩ := by
    intro z
    have hz := unpack_widths sp z
    unfold BV.resize
    have hn : ¬ (sp.f + 1) * 2 ≤ (unpack sp z).fraction.w := by omega
    simp only [hn, ite_false, Bool.false_and, Bool.false_eq_true]
  show BV.mul _ _ = _
  rw [hr x, hr y]
  unfold BV.mul
  simp only []
  have : (unpack sp x).fraction.v * (unpack sp y).fraction.v < 2 ^ ((sp.f + 1) * 2) := by
    calc _ < 2 ^ (sp.f + 1) * 2 ^ (sp.f + 1) := Nat.mul_lt_mul'' h1 h2
      _ = _ := by rw [← Nat.pow_add]; congr 1; omega
  rw [Nat.mod_eq_of_lt this]

/-- The exponent of the unpacked product is the sum of the exponents plus one. -/
theorem mul_exponent (x y : BV) (k : Nat) (hk : sp.e = k + 1) :
    (mulUnpacked sp x y).exponent.w = sp.e + 2 ∧ (mulUnpacked sp x y).exponent.Wf ∧
    (mulUnpacked sp x y).exponent.toInt =
      (unpack sp x).exponent.toInt + (unpack sp y).exponent.toInt + 1 := by
  have h := mul_exp_toInt (unpack sp x).exponent (unpack sp y).exponent k
    (by rw [(unpack_widths sp x).2, hk]) (by rw [(unpack_widths sp y).2, hk])
    (unpack_exponent_wf sp x) (unpack_exponent_wf sp y)
  have e3 : k + 3 = sp.e + 2 := by omega
  rw [e3] at h
  exact h

/-- **`mul` is IEEE multiplication.**  For operands `x`, `y` of `width` bits,
mode literals `b` that denote `rm`, and a format with `f ≤ 2^e`, the result
has `width` bits and decodes to the rounding of the exact product
(`mulX`), with the overflow behaviour of `roundValC` (finding G1). -/
theorem mul_spec (b : RMBits) (rm : RM) (hb : b.Denotes rm) (x y : BV)
    (hx : x.w = sp.width) (hy : y.w = sp.width) (hfmt : sp.f ≤ 2 ^ sp.e) :
    (mul sp b x y).w = sp.width ∧
    dec sp (mul sp b x y) =
      roundValC sp rm (mulX ((dec sp x).toX sp) ((dec sp y).toX sp)) := by
  obtain ⟨k, hk⟩ : ∃ k, sp.e = k + 1 := ⟨sp.e - 1, by have := sp.he; omega⟩
  obtain ⟨ew, ewf, eint⟩ := mul_exponent sp x y k hk
  have hfr := mul_fraction sp x y
  have hfw : (mulUnpacked sp x y).fraction.w = 2 * sp.f + 2 := by rw [hfr]; show (sp.f + 1) * 2 = _; omega
  have hfv : (mulUnpacked sp x y).fraction.v =
      (unpack sp x).fraction.v * (unpack sp y).fraction.v := by rw [hfr]
  have h1 := mul_unpack_fin_lt sp x
  have h2 := mul_unpack_fin_lt sp y
  have wff : (mulUnpacked sp x y).fraction.Wf := by
    rw [hfr]
    show _ < 2 ^ ((sp.f + 1) * 2)
    calc _ < 2 ^ (sp.f + 1) * 2 ^ (sp.f + 1) := Nat.mul_lt_mul'' h1 h2
      _ = _ := by rw [← Nat.pow_add]; congr 1; omega
  have hr := rounder_spec sp b rm hb (mulUnpacked sp x y) (by omega) wff (by omega) ewf ?_
  · refine ⟨hr.1, ?_⟩
    show dec sp (rounder sp b (mulUnpacked sp x y)) = _
    rw [hr.2]
    exact mul_val sp x y hx hy rm hfw hfv eint
  · -- the exponent after the normalization shift fits
    obtain ⟨-, -, hge, hge2⟩ := rounderEx0_spec sp (mulUnpacked sp x y) (by omega) ewf
    have hext : (rounderEx0 sp (mulUnpacked sp x y)).w + 1 ≤ rounderExt sp (mulUnpacked sp x y) :=
      Nat.le_max_right _ _
    have hp : 2 ^ (sp.e + 2) ≤ 2 ^ (rounderExt sp (mulUnpacked sp x y) - 1) := by
      apply Nat.pow_le_pow_right (by decide)
      have : sp.e + 2 ≤ (rounderEx0 sp (mulUnpacked sp x y)).w := by omega
      omega
    have hp' : (2 : Int) ^ (sp.e + 2) ≤ 2 ^ (rounderExt sp (mulUnpacked sp x y) - 1) := by
      exact_mod_cast hp
    have e2 : (2 : Int) ^ (sp.e + 2) = 4 * 2 ^ sp.e := by
      rw [Int.pow_succ, Int.pow_succ]; omega
    have hf' : (sp.f : Int) ≤ 2 ^ sp.e := by exact_mod_cast hfmt
    have r1 := toInt_range k (unpack sp x).exponent (by rw [(unpack_widths sp x).2, hk])
      (unpack_exponent_wf sp x)
    have r2 := toInt_range k (unpack sp y).exponent (by rw [(unpack_widths sp y).2, hk])
      (unpack_exponent_wf sp y)
    have e3 : (2 : Int) ^ sp.e = 2 * 2 ^ k := by rw [hk, Int.pow_succ]; omega
    rw [eint, hfw]
    omega

end FloatBv
