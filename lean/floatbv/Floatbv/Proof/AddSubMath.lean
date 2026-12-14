/-
Module: The arithmetic of `add_sub`: aligning with a sticky bit keeps the rounding

No circuits here.  `add_sub` shifts the smaller operand right by the
exponent difference, ORs the bits it loses into the lowest bit (the sticky
bit), adds, and rounds.  This module proves that rounding the aligned sum
is rounding the exact sum.

* `addSub_roundMag_sticky`: let `MA` be odd with at least `f + 3` bits,
  and let `(MA-1) * 2^c < Mt < (MA+1) * 2^c`, so that the exact value
  `Mt * 2^(X - c)` lies strictly between `(MA-1) * 2^X` and `(MA+1) * 2^X`.
  Then `Mt * 2^(X-c)` and `MA * 2^X` round alike, in every mode: the
  rounding discards at least two bits of `MA`, so the position of the
  value relative to every multiple of 2 is all the rounding looks at.
* `addSub_sticky_rel`: the sticky shift of `8 * Fs` has that relation to
  the exact quotient, when the shift distance is the true one, or when it
  was limited to `limit ≥ f + 3` (`limit_distance`).
* `addSub_round_aligned`: the combination for the sum.
-/

import Floatbv.Proof.RoundAndPack

namespace Floatbv

open Flattening

/-! ## Division and remainder by `2^(da + c)` for a value near an odd number -/

theorem addSub_divmod (MA Mt c da : Nat) (hda : 2 ≤ da) (hodd : MA % 2 = 1)
    (hlo : (MA - 1) * 2 ^ c < Mt) (hhi : Mt < (MA + 1) * 2 ^ c) :
    Mt / 2 ^ (da + c) = MA / 2 ^ da ∧ MA % 2 ^ da % 2 = 1 ∧
    (MA % 2 ^ da - 1) * 2 ^ c < Mt % 2 ^ (da + c) ∧
    Mt % 2 ^ (da + c) < (MA % 2 ^ da + 1) * 2 ^ c := by
  obtain ⟨H, hH⟩ : ∃ H, 2 ^ da = 2 * H := ⟨2 ^ (da - 1), by
    rw [← Nat.pow_succ']; congr 1; omega⟩
  have hH2 : 2 ≤ H := by
    have : 2 ^ 2 ≤ 2 ^ da := Nat.pow_le_pow_right (by decide) hda
    omega
  have hK : 0 < 2 ^ c := Nat.two_pow_pos c
  generalize hP : 2 ^ da = P at *
  generalize hK' : 2 ^ c = K at *
  have hPK : 2 ^ (da + c) = P * K := by rw [Nat.pow_add, hP, hK']
  rw [hPK]
  have hPpos : 0 < P := by omega
  have hdm := Nat.div_add_mod MA P
  have hml := Nat.mod_lt MA hPpos
  generalize MA / P = m0 at *
  generalize hra : MA % P = ra at *
  have hmul : P * m0 = 2 * (H * m0) := by rw [hH, Nat.mul_assoc]
  have hra1 : ra % 2 = 1 := by omega
  -- the quotient
  have hq : Mt / (P * K) = m0 := by
    apply Nat.div_eq_of_lt_le
    · have h1 : P * m0 ≤ MA - 1 := by omega
      have h2 := Nat.mul_le_mul_right K h1
      have : m0 * (P * K) = P * m0 * K := by ac_rfl
      omega
    · have h1 : MA + 1 ≤ P * m0 + P := by omega
      have h2 := Nat.mul_le_mul_right K h1
      have e1 : (P * m0 + P) * K = (m0 + 1) * (P * K) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; ac_rfl
      omega
  refine ⟨hq, hra1, ?_, ?_⟩
  · have hmod := Nat.div_add_mod Mt (P * K)
    rw [hq] at hmod
    have e1 : (MA - 1) * K = P * m0 * K + (ra - 1) * K := by
      have : MA - 1 = P * m0 + (ra - 1) := by omega
      rw [this, Nat.add_mul]
    have e2 : P * K * m0 = P * m0 * K := by ac_rfl
    omega
  · have hmod := Nat.div_add_mod Mt (P * K)
    rw [hq] at hmod
    have e1 : (MA + 1) * K = P * m0 * K + (ra + 1) * K := by
      have : MA + 1 = P * m0 + (ra + 1) := by omega
      rw [this, Nat.add_mul]
    have e2 : P * K * m0 = P * m0 * K := by ac_rfl
    omega

theorem addSub_roundUp_eq (rm : RM) (neg : Bool) (m0 MA Mt c da : Nat) (hda : 2 ≤ da)
    (hodd : MA % 2 = 1)
    (hlo : (MA - 1) * 2 ^ c < Mt) (hhi : Mt < (MA + 1) * 2 ^ c) :
    roundUp rm neg m0 (Mt % 2 ^ (da + c)) (da + c) = roundUp rm neg m0 (MA % 2 ^ da) da := by
  obtain ⟨-, h1, h2, h3⟩ := addSub_divmod MA Mt c da hda hodd hlo hhi
  obtain ⟨H, hH⟩ : ∃ H, 2 ^ da = 2 * H := ⟨2 ^ (da - 1), by
    rw [← Nat.pow_succ']; congr 1; omega⟩
  have hH2 : 2 ≤ H := by
    have : 2 ^ 2 ≤ 2 ^ da := Nat.pow_le_pow_right (by decide) hda
    omega
  have hHe : 2 ^ (da - 1) = H := by
    have : 2 ^ da = 2 * 2 ^ (da - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    omega
  have hHt : 2 ^ (da + c - 1) = H * 2 ^ c := by
    rw [show da + c - 1 = (da - 1) + c by omega, Nat.pow_add, hHe]
  have hHev : H % 2 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, da = k + 2 := ⟨da - 2, by omega⟩
    have : 2 ^ da = 4 * 2 ^ k := by rw [hk, Nat.pow_add]; omega
    omega
  unfold roundUp
  simp only [hHt, hHe]
  generalize MA % 2 ^ da = ra at *
  generalize Mt % 2 ^ (da + c) = rt at *
  generalize 2 ^ c = K at *
  have hr0 : 0 < ra := by omega
  have hrt0 : 0 < rt := by omega
  have hne : ra ≠ H := by omega
  have hge : ra ≥ H + 1 ∨ ra + 1 ≤ H := by omega
  have e4 : decide (rt > 0) = decide (ra > 0) := by simp [hr0, hrt0]
  have key : decide (rt > H * K) = decide (ra > H) ∧ decide (rt = H * K) = decide (ra = H) ∧
      decide (rt ≥ H * K) = decide (ra ≥ H) := by
    rcases hge with hg | hl
    · have h4 : H * K ≤ (ra - 1) * K := Nat.mul_le_mul_right K (by omega)
      have h6 : ¬ (rt = H * K) := by omega
      simp [h6, hne, show H * K < rt by omega, show H < ra by omega,
        show H * K ≤ rt by omega, show H ≤ ra by omega]
    · have h4 : (ra + 1) * K ≤ H * K := Nat.mul_le_mul_right K hl
      have h6 : ¬ (rt = H * K) := by omega
      simp [h6, hne, show ¬ H * K < rt by omega, show ¬ H < ra by omega,
        show ¬ H * K ≤ rt by omega, show ¬ H ≤ ra by omega]
  obtain ⟨k1, k2, k3⟩ := key
  cases rm <;> simp [k1, k2, k3, e4]

/-- Rounding is the same for a value strictly between `(MA - 1) * 2^(X-c)` and
`(MA + 1) * 2^(X-c)` as for `MA * 2^X`, when `MA` is odd and has at least
`f + 3` bits. -/
theorem addSub_roundMag_sticky (sp : FSpec) (rm : RM) (neg : Bool) (MA Mt c : Nat) (X : Int)
    (hbig : 2 ^ (sp.f + 2) ≤ MA) (hodd : MA % 2 = 1)
    (hlo : (MA - 1) * 2 ^ c < Mt) (hhi : Mt < (MA + 1) * 2 ^ c) :
    roundMag sp rm neg Mt (X - c) = roundMag sp rm neg MA X := by
  have hMA : MA ≠ 0 := by
    have := Nat.two_pow_pos (sp.f + 2); omega
  have hMt : Mt ≠ 0 := by
    have : 0 < (MA - 1) * 2 ^ c := by
      apply Nat.mul_pos _ (Nat.two_pow_pos c)
      have := Nat.two_pow_pos (sp.f + 2)
      have : 2 ≤ 2 ^ (sp.f + 2) := by
        have : 2 ^ 1 ≤ 2 ^ (sp.f + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      omega
    omega
  -- the length of MA
  generalize hl : Nat.log2 MA = l
  have hl' := (Nat.log2_eq_iff hMA).mp hl
  have hlge : sp.f + 2 ≤ l := by
    have : 2 ^ (sp.f + 2) < 2 ^ (l + 1) := Nat.lt_of_le_of_lt hbig hl'.2
    have := (Nat.pow_lt_pow_iff_right (by decide)).mp this
    by_cases h : l = sp.f + 1
    · subst h
      -- MA < 2^(f+2) contradicts hbig
      exact absurd hl'.2 (by omega)
    · omega
  have hpl : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [Nat.pow_succ]; omega
  have hpl2 : 2 ^ l = 2 * 2 ^ (l - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hlt : 2 ^ l < MA := by
    have : 2 ^ l ≠ MA := by omega
    omega
  have hlogt : Nat.log2 Mt = l + c := by
    rw [Nat.log2_eq_iff hMt]
    constructor
    · have h1 : 2 ^ l ≤ MA - 1 := by omega
      have h2 := Nat.mul_le_mul_right (2 ^ c) h1
      rw [← Nat.pow_add] at h2
      omega
    · have h1 : MA + 1 ≤ 2 ^ (l + 1) := by omega
      have h2 := Nat.mul_le_mul_right (2 ^ c) h1
      rw [← Nat.pow_add] at h2
      rw [show l + c + 1 = (l + 1) + c by omega]
      omega
  unfold roundMag
  rw [ite_neg' hMA, ite_neg' hMt, hl, hlogt]
  simp only []
  have hq : max sp.qmin (X - c + ((l + c + 1 : Nat) : Int) - ((sp.f + 1 : Nat) : Int)) =
      max sp.qmin (X + ((l + 1 : Nat) : Int) - ((sp.f + 1 : Nat) : Int)) := by
    congr 1; omega
  rw [hq]
  generalize hqq : max sp.qmin (X + ((l + 1 : Nat) : Int) - ((sp.f + 1 : Nat) : Int)) = q
  have hq2 : X + 2 ≤ q := by omega
  rw [ite_neg' (by omega), ite_neg' (by omega)]
  have hd : (q - (X - c)).toNat = (q - X).toNat + c := by omega
  have hda : 2 ≤ (q - X).toNat := by omega
  simp only [hd]
  obtain ⟨hdiv, -⟩ := addSub_divmod MA Mt c (q - X).toNat hda hodd hlo hhi
  rw [hdiv, addSub_roundUp_eq rm neg _ MA Mt c _ hda hodd hlo hhi]

/-! ## The sticky shift -/

/-- The smaller operand after `sticky_right_shift` by `dl` and ORing the
sticky bit into bit 0: `y / 2^dl`, with bit 0 set if a set bit was lost. -/
def addSubShift (y dl : Nat) : Nat :=
  if y % 2 ^ dl ≠ 0 ∧ y / 2 ^ dl % 2 = 0 then y / 2 ^ dl + 1 else y / 2 ^ dl

/-- The aligned operand is the exact quotient `y / 2^d`, or odd and within one
of it.  `dl` is the limited distance. -/
theorem addSub_sticky_rel (f y d dl : Nat) (hy : y < 2 ^ (f + 4))
    (hd : dl = d ∨ (dl < d ∧ f + 3 ≤ dl)) :
    y = addSubShift y dl * 2 ^ d ∨
    (addSubShift y dl % 2 = 1 ∧ (addSubShift y dl - 1) * 2 ^ d < y ∧
      y < (addSubShift y dl + 1) * 2 ^ d) := by
  have hD : 0 < 2 ^ dl := Nat.two_pow_pos dl
  unfold addSubShift
  rcases hd with rfl | ⟨hlt, hf⟩
  · have hdm := Nat.div_add_mod y (2 ^ dl)
    have hml := Nat.mod_lt y hD
    generalize y / 2 ^ dl = q at *
    generalize y % 2 ^ dl = r at *
    generalize 2 ^ dl = D at *
    by_cases hr : r = 0
    · left; subst hr; simp; rw [Nat.mul_comm]; omega
    · right
      rw [Nat.mul_comm D q] at hdm
      by_cases hq : q % 2 = 0
      · simp only [ne_eq, hr, not_false_eq_true, hq, and_self, ite_true]
        have h1 : (q + 1 + 1) * D = q * D + D + D := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        refine ⟨by omega, ?_, ?_⟩
        · simp only [Nat.add_sub_cancel]; omega
        · omega
      · simp only [ne_eq, hq, and_false, ite_false]
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        have h1 : (q' + 1 + 1) * D = q' * D + D + D := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        have h2 : (q' + 1) * D = q' * D + D := by rw [Nat.add_mul, Nat.one_mul]
        refine ⟨by omega, ?_, ?_⟩
        · simp only [Nat.add_sub_cancel]; omega
        · omega
  · -- limited: `y < 2^(dl+1)`, so the quotient is 0 or 1
    have hy2 : y < 2 ^ (dl + 1) := by
      exact Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega))
    have hdd : 2 ^ (dl + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
    have hp1 : 2 ^ (dl + 1) = 2 * 2 ^ dl := by rw [Nat.pow_succ]; omega
    have hdm := Nat.div_add_mod y (2 ^ dl)
    have hml := Nat.mod_lt y hD
    generalize y / 2 ^ dl = q at *
    generalize y % 2 ^ dl = r at *
    generalize 2 ^ dl = D at *
    generalize 2 ^ d = DD at *
    by_cases hy0 : y = 0
    · left; subst hy0
      have hq0 : q = 0 := by
        rcases Nat.eq_zero_or_pos q with h | h
        · exact h
        · have : D * 1 ≤ D * q := Nat.mul_le_mul_left D h
          omega
      have hr0 : r = 0 := by subst hq0; omega
      subst hq0; subst hr0; simp
    · right
      have hq : q ≤ 1 := by
        rcases Nat.lt_or_ge 1 q with h | h
        · have : D * 2 ≤ D * q := Nat.mul_le_mul_left D h
          omega
        · exact h
      have hq1 : q = 0 ∨ q = 1 := by omega
      rcases hq1 with rfl | rfl
      · have hr : r ≠ 0 := by omega
        simp only [ne_eq, hr, not_false_eq_true, Nat.zero_mod, and_self, ite_true]
        simp only [Nat.zero_add, Nat.sub_self, Nat.zero_mul]
        refine ⟨trivial, by omega, by omega⟩
      · simp only [Nat.one_mod]
        by_cases hr : r = 0
        · simp only [ne_eq, hr, not_true_eq_false, false_and, ite_false]
          refine ⟨trivial, ?_, ?_⟩ <;> omega
        · simp only [ne_eq, hr, not_false_eq_true, Nat.one_mod, Nat.one_ne_zero, and_false,
            ite_false]
          refine ⟨trivial, ?_, ?_⟩ <;> omega

/-! ## Rounding the aligned sum -/

/-- The signed sum the circuit forms, in units of `2^(Eb - f - 3)`: the larger
operand (times 8) plus or minus the aligned smaller one. -/
def addSubVA (t : Bool) (Fb a : Nat) : Int := 8 * (Fb : Int) + (if t then -(a : Int) else a)

/-- The exact sum, in units of `2^(Eb - f - 3 - d)`. -/
def addSubVt (t : Bool) (Fb Fs d : Nat) : Int :=
  8 * (Fb : Int) * 2 ^ d + (if t then -(8 * (Fs : Int)) else 8 * (Fs : Int))

theorem addSub_close (sp : FSpec) (rm : RM) (sg : Bool) (MA Mt d : Nat) (X : Int)
    (hbig : 2 ^ (sp.f + 2) ≤ MA) (hodd : MA % 2 = 1)
    (hlo : (MA - 1) * 2 ^ d < Mt) (hhi : Mt < (MA + 1) * 2 ^ d) :
    roundValCpp sp rm (XVal.fin sg MA X) = roundValCpp sp rm (XVal.fin sg Mt (X - d)) := by
  rw [roundValCpp_fin, roundValCpp_fin, addSub_roundMag_sticky sp rm sg MA Mt d X hbig hodd hlo hhi]

theorem addSub_round_aligned (sp : FSpec) (rm : RM) (t : Bool) (Fb Fs d dl : Nat) (X : Int)
    (hFb : Fb < 2 ^ (sp.f + 1)) (hFs : Fs < 2 ^ (sp.f + 1)) (hbig : 0 < d → 2 ^ sp.f ≤ Fb)
    (hd : dl = d ∨ (dl < d ∧ sp.f + 3 ≤ dl)) :
    (addSubVA t Fb (addSubShift (8 * Fs) dl) = 0 ↔ addSubVt t Fb Fs d = 0) ∧
    (addSubVA t Fb (addSubShift (8 * Fs) dl) < 0 ↔ addSubVt t Fb Fs d < 0) ∧
    ∀ sg, addSubVA t Fb (addSubShift (8 * Fs) dl) ≠ 0 →
      roundValCpp sp rm (XVal.fin sg (addSubVA t Fb (addSubShift (8 * Fs) dl)).natAbs X) =
        roundValCpp sp rm (XVal.fin sg (addSubVt t Fb Fs d).natAbs (X - d)) := by
  have hy : 8 * Fs < 2 ^ (sp.f + 4) := by
    have : 2 ^ (sp.f + 4) = 8 * 2 ^ (sp.f + 1) := by
      rw [show sp.f + 4 = (sp.f + 1) + 3 by omega, Nat.pow_add]; omega
    omega
  have hrel := addSub_sticky_rel sp.f (8 * Fs) d dl hy hd
  generalize addSubShift (8 * Fs) dl = a at *
  have hD : 0 < 2 ^ d := Nat.two_pow_pos d
  by_cases hex : 8 * Fs = a * 2 ^ d
  · -- nothing was lost
    have hVt : addSubVt t Fb Fs d = addSubVA t Fb a * 2 ^ d := by
      unfold addSubVt addSubVA
      have h8 : (8 * (Fs : Int)) = (a : Int) * 2 ^ d := by exact_mod_cast hex
      rw [Int.add_mul, h8]
      cases t <;> simp [Int.neg_mul]
    rw [hVt]
    have hDi : (0 : Int) < 2 ^ d := by exact_mod_cast hD
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h; rw [h]; simp
      · intro h
        rcases Int.mul_eq_zero.mp h with h | h
        · exact h
        · omega
    · constructor
      · intro h; exact Int.mul_neg_of_neg_of_pos h hDi
      · intro h
        by_cases h1 : addSubVA t Fb a < 0
        · exact h1
        · have := Int.mul_nonneg (Int.not_lt.mp h1) (Int.le_of_lt hDi); omega
    · intro sg _
      have : (addSubVA t Fb a * 2 ^ d).natAbs = (addSubVA t Fb a).natAbs * 2 ^ d := by
        rw [Int.natAbs_mul]; simp
      rw [this, roundValCpp_scale]
  · obtain ⟨hodd, hl, hh⟩ : a % 2 = 1 ∧ (a - 1) * 2 ^ d < 8 * Fs ∧ 8 * Fs < (a + 1) * 2 ^ d := by
      rcases hrel with h | h
      · exact absurd (by rw [h]) hex
      · exact h
    -- bits were lost, so `d ≥ 4`
    have hd4 : 4 ≤ d := by
      rcases Nat.lt_or_ge d 4 with h | h
      · exfalso
        obtain ⟨k, hk0⟩ : 2 ^ d ∣ 8 * Fs := by
          have : 2 ^ d ∣ 2 ^ 3 := Nat.pow_dvd_pow 2 (by omega)
          exact Nat.dvd_trans this ⟨Fs, by omega⟩
        have hk : 8 * Fs = k * 2 ^ d := by rw [hk0, Nat.mul_comm]
        have h1 : (a - 1) * 2 ^ d < k * 2 ^ d := by rw [← hk]; exact hl
        have h2 : k * 2 ^ d < (a + 1) * 2 ^ d := by rw [← hk]; exact hh
        have := Nat.lt_of_mul_lt_mul_right h1
        have := Nat.lt_of_mul_lt_mul_right h2
        have hka : k = a := by omega
        exact hex (by rw [hk, hka])
      · exact h
    have hFb' : 2 ^ sp.f ≤ Fb := hbig (by omega)
    have hpf : 2 ^ (sp.f + 4) = 16 * 2 ^ sp.f := by rw [Nat.pow_add]; omega
    have hpf2 : 2 ^ (sp.f + 2) = 4 * 2 ^ sp.f := by rw [Nat.pow_add]; omega
    have hD16 : 16 ≤ 2 ^ d := by
      have : 2 ^ 4 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd4
      simpa using this
    have hpos := Nat.two_pow_pos sp.f
    have ha1 : 1 ≤ a := by omega
    have h16 : (a - 1) * 16 ≤ (a - 1) * 2 ^ d := Nat.mul_le_mul_left _ hD16
    have haf : a ≤ 2 ^ sp.f := by omega
    have e1 : (a - 1) * 2 ^ d + 2 ^ d = a * 2 ^ d := by
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
    have e2 : (a + 1) * 2 ^ d = a * 2 ^ d + 2 ^ d := by rw [Nat.add_mul, Nat.one_mul]
    -- the sums are positive and the lengths agree
    have hMA : 2 ^ (sp.f + 2) ≤ 8 * Fb - a := by omega
    cases t
    · have hVA : addSubVA false Fb a = ((8 * Fb + a : Nat) : Int) := by
        unfold addSubVA; simp
      have hVt : addSubVt false Fb Fs d = ((8 * Fb * 2 ^ d + 8 * Fs : Nat) : Int) := by
        unfold addSubVt; simp
      have hp1 : 0 < 8 * Fb + a := by omega
      have hp2 : 0 < 8 * Fb * 2 ^ d + 8 * Fs := by omega
      rw [hVA, hVt]
      refine ⟨by omega, by omega, fun sg _ => ?_⟩
      rw [Int.natAbs_natCast, Int.natAbs_natCast]
      apply addSub_close sp rm sg _ _ d X (by omega) (by omega)
      · have : (8 * Fb + a - 1) * 2 ^ d = 8 * Fb * 2 ^ d + (a - 1) * 2 ^ d := by
          rw [show 8 * Fb + a - 1 = 8 * Fb + (a - 1) by omega, Nat.add_mul]
        omega
      · have : (8 * Fb + a + 1) * 2 ^ d = 8 * Fb * 2 ^ d + (a + 1) * 2 ^ d := by
          rw [show 8 * Fb + a + 1 = 8 * Fb + (a + 1) by omega, Nat.add_mul]
        omega
    · have hVA : addSubVA true Fb a = ((8 * Fb - a : Nat) : Int) := by
        unfold addSubVA; simp; omega
      have hZ : 8 * Fs ≤ 8 * Fb * 2 ^ d := by
        have : 8 * Fb * 16 ≤ 8 * Fb * 2 ^ d := Nat.mul_le_mul_left _ hD16
        omega
      have hVt : addSubVt true Fb Fs d = ((8 * Fb * 2 ^ d - 8 * Fs : Nat) : Int) := by
        unfold addSubVt; simp only [ite_true]; rw [Int.ofNat_sub hZ]; push_cast; omega
      have hZ2 : (a + 1) * 2 ^ d ≤ 8 * Fb * 2 ^ d := by
        have : (a + 1) * 2 ^ d ≤ (8 * Fb) * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
        exact this
      have hp1 : 0 < 8 * Fb - a := by omega
      have hp2 : 0 < 8 * Fb * 2 ^ d - 8 * Fs := by omega
      rw [hVA, hVt]
      refine ⟨by omega, by omega, fun sg _ => ?_⟩
      rw [Int.natAbs_natCast, Int.natAbs_natCast]
      apply addSub_close sp rm sg _ _ d X hMA (by omega)
      · have : (8 * Fb - a - 1) * 2 ^ d = 8 * Fb * 2 ^ d - (a + 1) * 2 ^ d := by
          rw [show 8 * Fb - a - 1 = 8 * Fb - (a + 1) by omega, Nat.sub_mul]
        omega
      · have : (8 * Fb - a + 1) * 2 ^ d = 8 * Fb * 2 ^ d - (a - 1) * 2 ^ d := by
          rw [show 8 * Fb - a + 1 = 8 * Fb - (a - 1) by omega, Nat.sub_mul]
        omega

end Floatbv
