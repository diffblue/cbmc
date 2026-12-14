/-
Module: rounding a quotient, from the quotient and a sticky bit

The arithmetic behind `div`, independent of any circuit.  `divRatMag`
is IEEE rounding of the exact rational `num / den * 2^X` to the format, in
the same units as `roundMag` (`Spec/Round.lean` of `../floatbv`): the
number is rounded to a multiple of `2^q`, where `q` is the larger of the
exponent of the smallest subnormal and `floor(log2 value) - f`, to nearest
(ties to even, or away) or in a direction (§4.3); the result is the scaled
magnitude `m * 2^(q - qmin)`.

`div_core`: if the integer quotient `Q = N / B` has at least `f + 2` bits,
then the number `(2 * Q + sticky) * 2^(Y - 1)`, with `sticky` one iff the
division has a remainder, rounds as the exact quotient `N / B * 2^Y`:
`roundMag (2 * Q + sticky) (Y - 1) = divRatMag N B Y`.  Only one bit of the
quotient below the guard bit is kept, and that is what `float_bvt::div`
does.

`div_ratMag_one` checks the definition of `divRatMag` against `roundMag`
for integers (`den = 1`).
-/

import FloatBv.Proof.MulScale

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

/-- Whether to round the magnitude up, given the sign, the lowest kept bit, and the
dropped part `R / D` (`0 ≤ R < D`): `R / D` against one half is `2 * R` against `D`. -/
def divRoundUp (rm : RM) (neg : Bool) (m0 R D : Nat) : Bool :=
  match rm with
  | .even => decide (D < 2 * R) || (decide (2 * R = D) && m0 % 2 == 1)
  | .away => decide (D ≤ 2 * R)
  | .zero => false
  | .plusInf => !neg && decide (0 < R)
  | .minusInf => neg && decide (0 < R)

/-- The rational `n / d` rounded to an integer. -/
def divRound (rm : RM) (neg : Bool) (n d : Nat) : Nat :=
  n / d + (divRoundUp rm neg (n / d) (n % d) d).toNat

/-- `floor (log2 (num / den))` for `num > 0`, `den > 0`: the integer part of the
quotient after scaling by `2^c`, with `2^c > den`, has at least one bit. -/
def divFlog2 (num den : Nat) : Int :=
  ((num * 2 ^ (Nat.log2 den + 1) / den).log2 : Int) - ((Nat.log2 den + 1 : Nat) : Int)

/-- IEEE rounding of `num / den * 2^X` (`den > 0`) to the format, as a scaled magnitude
(`roundMag`'s units, before the overflow check). -/
def divRatMag (rm : RM) (neg : Bool) (num den : Nat) (X : Int) : Nat :=
  if num = 0 then 0
  else
    let q : Int := max sp.qmin (divFlog2 num den + X - sp.f)
    divRound rm neg (num * 2 ^ (X - q).toNat) (den * 2 ^ (q - X).toNat) *
      2 ^ (q - sp.qmin).toNat

theorem div_log2_ext (N B c : Nat) (hB : 0 < B) (hQ : 1 ≤ N / B) :
    Nat.log2 (N * 2 ^ c / B) = Nat.log2 (N / B) + c := by
  have hQ0 : N / B ≠ 0 := by omega
  have hP := Nat.two_pow_pos c
  have hlo : 2 ^ Nat.log2 (N / B) ≤ N / B := Nat.log2_self_le hQ0
  have hhi : N / B < 2 ^ (Nat.log2 (N / B) + 1) := Nat.lt_log2_self
  have h1 : N / B * 2 ^ c ≤ N * 2 ^ c / B := by
    rw [Nat.le_div_iff_mul_le hB]
    calc N / B * 2 ^ c * B = N / B * B * 2 ^ c := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ c) B, ← Nat.mul_assoc]
      _ ≤ N * 2 ^ c := Nat.mul_le_mul_right _ (Nat.div_mul_le_self N B)
  have h2 : N * 2 ^ c / B < (N / B + 1) * 2 ^ c := by
    rw [Nat.div_lt_iff_lt_mul hB]
    have := Nat.lt_mul_div_succ N hB
    calc N * 2 ^ c < B * (N / B + 1) * 2 ^ c := Nat.mul_lt_mul_of_pos_right this hP
      _ = (N / B + 1) * 2 ^ c * B := by
          rw [Nat.mul_assoc]; exact Nat.mul_comm _ _
  have hne : N * 2 ^ c / B ≠ 0 := by
    have : 0 < N / B * 2 ^ c := Nat.mul_pos (by omega) hP
    omega
  apply (Nat.log2_eq_iff hne).mpr
  constructor
  · calc 2 ^ (Nat.log2 (N / B) + c) = 2 ^ Nat.log2 (N / B) * 2 ^ c := Nat.pow_add _ _ _
      _ ≤ N / B * 2 ^ c := Nat.mul_le_mul_right _ hlo
      _ ≤ _ := h1
  · calc N * 2 ^ c / B < (N / B + 1) * 2 ^ c := h2
      _ ≤ 2 ^ (Nat.log2 (N / B) + 1) * 2 ^ c := Nat.mul_le_mul_right _ hhi
      _ = _ := by rw [← Nat.pow_add]; congr 1; omega

theorem div_flog2_eq (N B : Nat) (hB : 0 < B) (hQ : 1 ≤ N / B) :
    divFlog2 N B = (Nat.log2 (N / B) : Int) := by
  unfold divFlog2
  rw [div_log2_ext N B _ hB hQ]
  push_cast
  omega

/-- The comparison of the dropped part of a quotient with one half, in the two ways. -/
theorem div_cmp_lt (B h c r : Nat) (hr : r < B) (hc : c < h) :
    2 * (r + B * c) < B * (2 * h) := by
  have h1 : B * (c + 1) ≤ B * h := Nat.mul_le_mul_left B hc
  have h2 : B * (c + 1) = B * c + B := Nat.mul_add_one B c
  have h3 : B * (2 * h) = 2 * (B * h) := by rw [Nat.mul_left_comm]
  omega

theorem div_cmp_gt (B h c r : Nat) (hr : r < B) (hc : h < c) :
    B * (2 * h) < 2 * (r + B * c) := by
  have h1 : B * (h + 1) ≤ B * c := Nat.mul_le_mul_left B hc
  have h2 : B * (h + 1) = B * h + B := Nat.mul_add_one B h
  have h3 : B * (2 * h) = 2 * (B * h) := by rw [Nat.mul_left_comm]
  omega

theorem div_cmp_eq (B h r : Nat) :
    2 * (r + B * h) - B * (2 * h) = 2 * r ∧ B * (2 * h) = 2 * (B * h) := by
  have h3 : B * (2 * h) = 2 * (B * h) := by rw [Nat.mul_left_comm]
  omega

/-- The three comparisons of the dropped part with one half, for the exact quotient
and for the quotient with a sticky bit. -/
theorem div_cmp_iff (B h c r : Nat) (hB : 0 < B) (hr : r < B) (hc : c < 2 * h) :
    (B * (2 * h) < 2 * (r + B * c) ↔ 2 * h < 2 * c + (if r = 0 then 0 else 1)) ∧
    (2 * (r + B * c) = B * (2 * h) ↔ 2 * c + (if r = 0 then 0 else 1) = 2 * h) ∧
    (B * (2 * h) ≤ 2 * (r + B * c) ↔ 2 * h ≤ 2 * c + (if r = 0 then 0 else 1)) ∧
    (0 < r + B * c ↔ 0 < 2 * c + (if r = 0 then 0 else 1)) := by
  obtain ⟨d1, d2⟩ := div_cmp_eq B h r
  have hBc : 0 < c → 0 < B * c := fun h => Nat.mul_pos hB h
  have hBc' : c = 0 → B * c = 0 := fun h => by subst h; exact Nat.mul_zero B
  have hr0 : r = 0 ∨ 0 < r := by omega
  have hs : (r = 0 → (if r = 0 then 0 else 1) = (0 : Nat)) ∧
      (0 < r → (if r = 0 then 0 else 1) = (1 : Nat)) := by
    constructor
    · intro h; simp [h]
    · intro h; have : r ≠ 0 := by omega
      simp [this]
  obtain ⟨hs0, hs1⟩ := hs
  rcases Nat.lt_trichotomy c h with hlt | heq | hgt
  · have := div_cmp_lt B h c r hr hlt
    rcases hr0 with h0 | h0
    · rw [hs0 h0]; omega
    · rw [hs1 h0]; omega
  · subst heq
    rcases hr0 with h0 | h0
    · rw [hs0 h0]; omega
    · rw [hs1 h0]; omega
  · have := div_cmp_gt B h c r hr hgt
    rcases hr0 with h0 | h0
    · rw [hs0 h0]; omega
    · rw [hs1 h0]; omega

/-- `div_up_eq` for `2^e = 2h`. -/
theorem div_up_aux (rm : RM) (neg : Bool) (m0 B h c r d : Nat) (hd : 2 ^ (d - 1) = 2 * h)
    (hB : 0 < B) (hc : c < 2 * h) (hr : r < B) :
    divRoundUp rm neg m0 (r + B * c) (B * (2 * h)) =
      roundUp rm neg m0 (2 * c + (if r = 0 then 0 else 1)) d := by
  obtain ⟨e1, e2, e3, e4⟩ := div_cmp_iff B h c r hB hr hc
  unfold divRoundUp roundUp
  simp only [hd]
  cases rm <;> simp only [gt_iff_lt, ge_iff_le, decide_eq_decide.mpr e1, decide_eq_decide.mpr e2,
    decide_eq_decide.mpr e3, decide_eq_decide.mpr e4]

/-- The sticky rounding decision of the quotient `c / 2^e`, with a remainder `r` of the
division by `B` below it, is the one for the exact value. -/
theorem div_up_eq (rm : RM) (neg : Bool) (m0 B e c r : Nat) (hB : 0 < B) (he : 1 ≤ e)
    (hc : c < 2 ^ e) (hr : r < B) :
    divRoundUp rm neg m0 (r + B * c) (B * 2 ^ e) =
      roundUp rm neg m0 (2 * c + (if r = 0 then 0 else 1)) (e + 1) := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hP : 2 ^ (e' + 1) = 2 * 2 ^ e' := Nat.pow_succ'
  rw [hP] at hc ⊢
  exact div_up_aux rm neg m0 B (2 ^ e') c r (e' + 1 + 1) (by rw [Nat.add_sub_cancel, hP]) hB hc hr

theorem div_two_mul_divmod (Q s P : Nat) (hs : s ≤ 1) (hP : 0 < P) :
    (2 * Q + s) / (2 * P) = Q / P ∧ (2 * Q + s) % (2 * P) = 2 * (Q % P) + s := by
  have hQ := Nat.div_add_mod Q P
  have hc := Nat.mod_lt Q hP
  have h1 : (Q / P = Q / P ∧ Q % P = Q % P) := ⟨rfl, rfl⟩
  have key := (Nat.div_mod_unique (a := 2 * Q + s) (b := 2 * P) (d := Q / P)
    (c := 2 * (Q % P) + s) (by omega)).mpr ⟨by
      have : 2 * P * (Q / P) = 2 * (P * (Q / P)) := Nat.mul_assoc _ _ _
      omega, by omega⟩
  exact ⟨key.1, key.2⟩

/-- **Division with a sticky bit rounds like the exact quotient.**  If `N / B` has at least
`f + 2` bits, rounding `(2 * (N / B) + sticky) * 2^(Y - 1)` is rounding `N / B * 2^Y`. -/
theorem div_core (rm : RM) (neg : Bool) (N B : Nat) (Y : Int) (hB : 0 < B)
    (hQ : 2 ^ (sp.f + 1) ≤ N / B) :
    divRatMag sp rm neg N B Y =
      roundMag sp rm neg (2 * (N / B) + (if N % B = 0 then 0 else 1)) (Y - 1) := by
  have hQ1 : 1 ≤ N / B := by
    have := Nat.two_pow_pos (sp.f + 1); omega
  have hQ0 : N / B ≠ 0 := by omega
  have hN0 : N ≠ 0 := by
    intro h; rw [h] at hQ1; simp at hQ1
  have hflog := div_flog2_eq N B hB hQ1
  have hlogQ : sp.f + 1 ≤ Nat.log2 (N / B) := (Nat.le_log2 hQ0).mpr hQ
  have hQlo : 2 ^ Nat.log2 (N / B) ≤ N / B := Nat.log2_self_le hQ0
  have hQhi : N / B < 2 ^ (Nat.log2 (N / B) + 1) := Nat.lt_log2_self
  obtain ⟨sb, hsb⟩ : ∃ sb, sb = (if N % B = 0 then 0 else 1) := ⟨_, rfl⟩
  have hsb1 : sb ≤ 1 := by rw [hsb]; split <;> omega
  rw [← hsb]
  have hM0 : 2 * (N / B) + sb ≠ 0 := by omega
  have hlogM : Nat.log2 (2 * (N / B) + sb) = Nat.log2 (N / B) + 1 := by
    apply (Nat.log2_eq_iff hM0).mpr
    have hP2 : 2 ^ (Nat.log2 (N / B) + 1) = 2 * 2 ^ Nat.log2 (N / B) := Nat.pow_succ'
    have hP3 : 2 ^ (Nat.log2 (N / B) + 1 + 1) = 2 * 2 ^ (Nat.log2 (N / B) + 1) := Nat.pow_succ'
    constructor <;> omega
  unfold divRatMag roundMag
  simp only [hN0, hM0, ite_false, hflog, hlogM]
  unfold FSpec.qmin
  obtain ⟨q, hq⟩ : ∃ q : Int, q = max (1 - (sp.bias : Int) - sp.f)
      ((Nat.log2 (N / B) : Int) + Y - sp.f) := ⟨_, rfl⟩
  have hq2 : max (1 - (sp.bias : Int) - sp.f) (Y - 1 + ((Nat.log2 (N / B) + 1 + 1 : Nat) : Int) -
      ((sp.f + 1 : Nat) : Int)) = q := by rw [hq]; omega
  have hq3 : ¬ (q ≤ Y - 1) := by rw [hq]; omega
  rw [hq2, ← hq]
  rw [ite_neg' hq3]
  obtain ⟨e, he⟩ : ∃ e, e = (q - Y).toNat := ⟨_, rfl⟩
  have he1 : 1 ≤ e := by rw [he]; omega
  have hX : (Y - q).toNat = 0 := by omega
  have hd : (q - (Y - 1)).toNat = e + 1 := by rw [he]; omega
  simp only [hX, ← he, hd, Nat.pow_zero, Nat.mul_one]
  have hPe := Nat.two_pow_pos e
  have hdm := div_two_mul_divmod (N / B) sb (2 ^ e) hsb1 hPe
  have hP : 2 ^ (e + 1) = 2 * 2 ^ e := Nat.pow_succ'
  rw [hP, hdm.1, hdm.2]
  unfold divRound
  rw [← Nat.div_div_eq_div_mul]
  have hmm : N % (B * 2 ^ e) = N % B + B * (N / B % 2 ^ e) := Nat.mod_mul
  rw [hmm]
  have hup := div_up_eq rm neg (N / B / 2 ^ e) B e (N / B % 2 ^ e) (N % B) hB he1
    (Nat.mod_lt _ hPe) (Nat.mod_lt _ hB)
  rw [hup, hsb]

/-! ### The rational depends on the value only -/

theorem div_round_scale (rm : RM) (neg : Bool) (n d g : Nat) (hg : 0 < g) :
    divRound rm neg (n * g) (d * g) = divRound rm neg n d := by
  unfold divRound
  rw [Nat.mul_div_mul_right _ _ hg, Nat.mul_mod_mul_right]
  have e1 : (d * g < 2 * (n % d * g)) ↔ (d < 2 * (n % d)) := by
    rw [← Nat.mul_assoc 2, Nat.mul_lt_mul_right hg]
  have e2 : (2 * (n % d * g) = d * g) ↔ (2 * (n % d) = d) := by
    rw [← Nat.mul_assoc 2]
    constructor
    · intro h; exact Nat.eq_of_mul_eq_mul_right hg h
    · intro h; rw [h]
  have e3 : (d * g ≤ 2 * (n % d * g)) ↔ (d ≤ 2 * (n % d)) := by
    rw [← Nat.mul_assoc 2, Nat.mul_le_mul_right_iff hg]
  have e4 : (0 < n % d * g) ↔ (0 < n % d) := Nat.mul_pos_iff_of_pos_right hg
  unfold divRoundUp
  cases rm <;> simp only [decide_eq_decide.mpr e1, decide_eq_decide.mpr e2,
    decide_eq_decide.mpr e3, decide_eq_decide.mpr e4]

theorem div_flog2_scale (n d a b : Nat) (hn : 0 < n) (hd : 0 < d) :
    divFlog2 (n * 2 ^ a) (d * 2 ^ b) = divFlog2 n d + (a : Int) - (b : Int) := by
  have hd0 : d ≠ 0 := by omega
  unfold divFlog2
  rw [mul_log2_shift d b hd0]
  have hlt : d < 2 ^ (Nat.log2 d + 1) := Nat.lt_log2_self
  have hZ : 1 ≤ n * 2 ^ (Nat.log2 d + 1) / d := by
    rw [Nat.le_div_iff_mul_le hd]
    have : 1 ≤ n * 2 ^ (Nat.log2 d + 1) := Nat.mul_pos hn (Nat.two_pow_pos _)
    calc 1 * d = d := Nat.one_mul d
      _ ≤ 2 ^ (Nat.log2 d + 1) := Nat.le_of_lt hlt
      _ = 1 * 2 ^ (Nat.log2 d + 1) := (Nat.one_mul _).symm
      _ ≤ n * 2 ^ (Nat.log2 d + 1) := Nat.mul_le_mul_right _ hn
  have e1 : n * 2 ^ a * 2 ^ (Nat.log2 d + b + 1) =
      n * 2 ^ (Nat.log2 d + 1) * 2 ^ a * 2 ^ b := by
    rw [show Nat.log2 d + b + 1 = (Nat.log2 d + 1) + b by omega, Nat.pow_add (2) (Nat.log2 d + 1) b]
    ac_rfl
  rw [e1, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos b), div_log2_ext _ d a hd hZ]
  push_cast
  omega

theorem div_ratMag_scale (rm : RM) (neg : Bool) (n d a b : Nat) (X : Int) (hn : 0 < n)
    (hd : 0 < d) :
    divRatMag sp rm neg (n * 2 ^ a) (d * 2 ^ b) X = divRatMag sp rm neg n d (X + a - b) := by
  have hn1 : n * 2 ^ a ≠ 0 := Nat.mul_ne_zero (by omega) (by have := Nat.two_pow_pos a; omega)
  have hn2 : n ≠ 0 := by omega
  unfold divRatMag
  simp only [hn1, hn2, ite_false]
  rw [div_flog2_scale n d a b hn hd]
  obtain ⟨q, hq⟩ : ∃ q : Int, q = max sp.qmin (divFlog2 n d + (X + a - b) - sp.f) := ⟨_, rfl⟩
  have hq' : max sp.qmin (divFlog2 n d + a - b + X - sp.f) = q := by rw [hq]; omega
  rw [hq', ← hq]
  obtain ⟨u, hu1, hu2⟩ : ∃ u, (X - q).toNat + a = (X + a - b - q).toNat + u ∧
      (q - X).toNat + b = (q - (X + a - b)).toNat + u :=
    ⟨a + (X - q).toNat - (X + a - b - q).toNat, by omega, by omega⟩
  have e1 : n * 2 ^ a * 2 ^ (X - q).toNat = n * 2 ^ (X + a - b - q).toNat * 2 ^ u := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm a, hu1]
  have e2 : d * 2 ^ b * 2 ^ (q - X).toNat = d * 2 ^ (q - (X + a - b)).toNat * 2 ^ u := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm b, hu2]
  rw [e1, e2, div_round_scale _ _ _ _ _ (Nat.two_pow_pos u)]

/-! ### `divRatMag` is `roundMag` on integers -/

theorem div_up_one (rm : RM) (neg : Bool) (m0 R d : Nat) (hd : 1 ≤ d) :
    divRoundUp rm neg m0 R (2 ^ d) = roundUp rm neg m0 R d := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hP : 2 ^ (d' + 1) = 2 * 2 ^ d' := Nat.pow_succ'
  unfold divRoundUp roundUp
  rw [hP, Nat.add_sub_cancel]
  have e1 : (2 * 2 ^ d' < 2 * R) ↔ (R > 2 ^ d') := by omega
  have e2 : (2 * R = 2 * 2 ^ d') ↔ (R = 2 ^ d') := by omega
  have e3 : (2 * 2 ^ d' ≤ 2 * R) ↔ (R ≥ 2 ^ d') := by omega
  cases rm <;> simp only [decide_eq_decide.mpr e1, decide_eq_decide.mpr e2,
    decide_eq_decide.mpr e3]

/-- On integers (`den = 1`) the rational rounding is `roundMag`. -/
theorem div_ratMag_one (rm : RM) (neg : Bool) (M : Nat) (X : Int) :
    divRatMag sp rm neg M 1 X = roundMag sp rm neg M X := by
  by_cases hM : M = 0
  · subst hM; simp [divRatMag, roundMag]
  unfold divRatMag roundMag
  simp only [hM, ite_false]
  have hl : divFlog2 M 1 = (Nat.log2 M : Int) := by
    unfold divFlog2
    have h1 : Nat.log2 1 = 0 := rfl
    have h2 := mul_log2_shift M 1 hM
    rw [h1]
    simp only [Nat.zero_add, Nat.pow_one, Nat.div_one]
    rw [h2]; push_cast; omega
  rw [hl]
  unfold FSpec.qmin
  obtain ⟨q, hq⟩ : ∃ q : Int, q = max (1 - (sp.bias : Int) - sp.f) ((Nat.log2 M : Int) + X - sp.f) :=
    ⟨_, rfl⟩
  have hq2 : max (1 - (sp.bias : Int) - sp.f) (X + ((Nat.log2 M + 1 : Nat) : Int) -
      ((sp.f + 1 : Nat) : Int)) = q := by rw [hq]; omega
  rw [hq2, ← hq]
  by_cases h : q ≤ X
  · rw [ite_pos' h]
    have h1 : (q - X).toNat = 0 := by omega
    simp only [h1, Nat.pow_zero, Nat.mul_one]
    unfold divRound
    rw [Nat.div_one, Nat.mod_one]
    have hz : divRoundUp rm neg (M * 2 ^ (X - q).toNat) 0 1 = false := by
      cases rm <;> simp [divRoundUp]
    rw [hz, Bool.toNat_false, Nat.add_zero, Nat.mul_assoc, ← Nat.pow_add]
    congr 2
    omega
  · rw [ite_neg' h]
    obtain ⟨d, hd⟩ : ∃ d, d = (q - X).toNat := ⟨_, rfl⟩
    have h1 : (X - q).toNat = 0 := by omega
    have hd1 : 1 ≤ d := by omega
    simp only [h1, ← hd, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    unfold divRound
    rw [div_up_one rm neg _ _ d hd1]

end FloatBv
