import BigIntDiv.Prims

/-!
# `digit_cmp` and `guess_q`

`guess_q (r, y)` estimates the next quotient digit from the three most
significant digits `r[0]`, `r[-1]`, `r[-2]` of the current window of the
dividend and the two most significant digits `y[0]`, `y[-1]` of the
divisor.  `guessQ_bounds` shows that the estimate is the exact quotient
digit or one more, as `digit_div (r, y, yl, q, ql)` requires: it corrects
the estimate at most once.
-/

namespace BigIntDiv

/-! ## `digit_cmp (a, b, n)` -/

/-- `digit_cmp (a, b, n)` for digit strings of the same length: the first
difference from the most significant digit down decides. -/
def digitCmp : List Nat → List Nat → Ordering
  | a :: as, b :: bs =>
    match digitCmp as bs with
    | .eq => compare a b
    | o => o
  | _, _ => .eq

theorem digitCmp_eq_compare {B : Nat} :
    ∀ (as bs : List Nat), as.length = bs.length → Digits B as → Digits B bs →
      digitCmp as bs = compare (val B as) (val B bs) := by
  intro as
  induction as with
  | nil =>
    intro bs h _ _
    match bs, h with
    | [], _ => simp [digitCmp]
  | cons a as ih =>
    intro bs h ha hb
    match bs, h with
    | b :: bs, h =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have ih' := ih bs h ha.tail hb.tail
      have hA := ha.head
      have hB' := hb.head
      simp only [digitCmp, val_cons]
      rcases Nat.lt_trichotomy (val B as) (val B bs) with hl | he | hg
      · have : compare (val B as) (val B bs) = .lt := Nat.compare_eq_lt.mpr hl
        rw [ih', this]
        symm
        apply Nat.compare_eq_lt.mpr
        have : B * (val B as + 1) ≤ B * val B bs := Nat.mul_le_mul_left B hl
        nat_omega
      · rw [ih', he, (Nat.compare_eq_eq.mpr rfl)]
        rcases Nat.lt_trichotomy a b with h1 | h1 | h1
        · rw [Nat.compare_eq_lt.mpr h1, Nat.compare_eq_lt.mpr (by omega)]
        · rw [h1, Nat.compare_eq_eq.mpr rfl, Nat.compare_eq_eq.mpr rfl]
        · rw [Nat.compare_eq_gt.mpr h1, Nat.compare_eq_gt.mpr (by omega)]
      · have : compare (val B as) (val B bs) = .gt := Nat.compare_eq_gt.mpr hg
        rw [ih', this]
        symm
        apply Nat.compare_eq_gt.mpr
        have : B * (val B bs + 1) ≤ B * val B as := Nat.mul_le_mul_left B hg
        nat_omega

/-! ## `guess_q (r, y)` -/

/-- The first estimate in `guess_q`, with `r2 = r[0]`, `r1 = r[-1]` and
`y1 = y[0]`: `single_max` if `y[0] == r[0]`, else
`(r[0] << single_bits | r[-1]) / y[0]`.  (`guessStart_lt` shows that the
quotient is a digit, so its conversion to `onedig_t` keeps it.) -/
def guessStart (B r2 r1 y1 : Nat) : Nat :=
  if y1 = r2 then B - 1 else (r2 * B + r1) / y1

/-- `t` in `guess_q`: the three digits of `q * y[-1] + (q * y[0] << single_bits)`,
with `y1 = y[0]` and `y0 = y[-1]`. -/
def guessT (B q y1 y0 : Nat) : List Nat :=
  let p0 := q * y0
  let p1 := p0 / B + q * y1
  [p0 % B, p1 % B, p1 / B % B]

/-- The loop of `guess_q`: return `q` if `digit_cmp (t, r - 2, 3) <= 0`,
else decrement it.  (For `q = 0`, `t` is zero and the loop returns.) -/
def refine (B r2 r1 r0 y1 y0 : Nat) : Nat → Nat
  | 0 => 0
  | q + 1 =>
    if digitCmp (guessT B (q + 1) y1 y0) [r0, r1, r2] ≠ .gt then q + 1
    else refine B r2 r1 r0 y1 y0 q

/-- `guess_q (r, y)`, with `r2 = r[0]`, `r1 = r[-1]`, `r0 = r[-2]`,
`y1 = y[0]` and `y0 = y[-1]`. -/
def guessQ (B r2 r1 r0 y1 y0 : Nat) : Nat :=
  refine B r2 r1 r0 y1 y0 (guessStart B r2 r1 y1)

theorem guessT_val {B q y1 y0 : Nat} (hB : 0 < B) (hq : q < B) (hy1 : y1 < B)
    (hy0 : y0 < B) :
    val B (guessT B q y1 y0) = q * (y0 + B * y1) ∧ Digits B (guessT B q y1 y0) := by
  have hc : (q * y0 / B + q * y1) / B < B := by
    have h1 : q * y0 / B < B := by
      have := carry_lt (B := B) (c := 0) hB hq hy0
      simpa using this
    exact carry_lt h1 hq hy1
  refine ⟨?_, ?_⟩
  · simp only [guessT, val_cons, val_nil, Nat.mul_zero, Nat.add_zero]
    rw [Nat.mod_eq_of_lt hc, Nat.mod_add_div, Nat.mul_add B, ← Nat.add_assoc,
      Nat.mod_add_div, Nat.mul_add q, Nat.mul_left_comm]
  · intro d hd
    simp only [guessT, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h | h <;> rw [h] <;> exact Nat.mod_lt _ hB

/-- The comparison in `guess_q`'s loop is `q * (y1 * B + y0) <= r2 * B^2 +
r1 * B + r0`. -/
theorem refine_cond {B q r2 r1 r0 y1 y0 : Nat} (hB : 0 < B) (hq : q < B)
    (hr2 : r2 < B) (hr1 : r1 < B) (hr0 : r0 < B) (hy1 : y1 < B) (hy0 : y0 < B) :
    digitCmp (guessT B q y1 y0) [r0, r1, r2] ≠ .gt ↔
      q * (y0 + B * y1) ≤ r0 + B * (r1 + B * r2) := by
  obtain ⟨hv, hd⟩ := guessT_val hB hq hy1 hy0
  have hr : Digits B [r0, r1, r2] :=
    Digits.cons hr0 (Digits.cons hr1 (Digits.cons hr2 (Digits.nil B)))
  rw [digitCmp_eq_compare _ _ (by simp [guessT]) hd hr, hv]
  simp only [val_cons, val_nil, Nat.mul_zero, Nat.add_zero]
  constructor
  · intro h
    rcases Nat.lt_or_ge (r0 + B * (r1 + B * r2)) (q * (y0 + B * y1)) with h1 | h1
    · exact absurd (Nat.compare_eq_gt.mpr h1) h
    · exact h1
  · intro h h'
    have := Nat.compare_eq_gt.mp h'
    omega

section refine
variable {B r2 r1 r0 y1 y0 : Nat}

/-- The properties of `refine` that the bounds need, for estimates below
`B` (every digit is). -/
theorem refine_spec (hB : 0 < B) (hr2 : r2 < B) (hr1 : r1 < B) (hr0 : r0 < B)
    (hy1 : y1 < B) (hy0 : y0 < B) :
    ∀ q, q < B →
      refine B r2 r1 r0 y1 y0 q ≤ q ∧
      refine B r2 r1 r0 y1 y0 q * (y0 + B * y1) ≤ r0 + B * (r1 + B * r2) ∧
      ∀ m, m ≤ q → m * (y0 + B * y1) ≤ r0 + B * (r1 + B * r2) →
        m ≤ refine B r2 r1 r0 y1 y0 q := by
  intro q
  induction q with
  | zero =>
    intro _
    simp only [refine, Nat.zero_mul, Nat.zero_le, true_and]
    intro m hm _
    exact hm
  | succ q ih =>
    intro hq
    have hc := refine_cond (q := q + 1) hB hq hr2 hr1 hr0 hy1 hy0
    by_cases h : digitCmp (guessT B (q + 1) y1 y0) [r0, r1, r2] ≠ .gt
    · simp only [refine, h, if_true, Nat.le_refl, true_and, ne_eq, not_false_eq_true]
      exact ⟨hc.mp h, fun m hm _ => hm⟩
    · have hn : ¬ (q + 1) * (y0 + B * y1) ≤ r0 + B * (r1 + B * r2) :=
        fun h' => h (hc.mpr h')
      simp only [refine, h, if_false]
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      refine ⟨by omega, i2, ?_⟩
      intro m hm hm'
      rcases Nat.lt_or_ge m (q + 1) with hlt | hge
      · exact i3 m (by omega) hm'
      · have : m = q + 1 := by omega
        rw [this] at hm'
        exact absurd hm' hn

end refine

/-! ## The estimate is exact or one too large -/

/-- The divisor's two most significant digits are `y0`, `y1` (`y1 ≠ 0`)
and the window's three most significant digits are `r0`, `r1`, `r2`; the
window `W` is less than `B` times the divisor `Y` (its digits above the
lowest one denote less than the divisor).  Then `guess_q` returns `W / Y`
or `W / Y + 1`, and a digit. -/
theorem guessQ_bounds {B : Nat} (hB : 0 < B) {ylow wlow : List Nat}
    {y0 y1 r0 r1 r2 : Nat} (hlen : wlow.length = ylow.length)
    (hyl : Digits B ylow) (hwl : Digits B wlow) (hy0 : y0 < B) (hy1 : y1 < B)
    (hr0 : r0 < B) (hr1 : r1 < B) (hr2 : r2 < B) (hy1pos : 0 < y1)
    (hW : val B (wlow ++ [r0, r1, r2]) < B * val B (ylow ++ [y0, y1])) :
    let W := val B (wlow ++ [r0, r1, r2])
    let Y := val B (ylow ++ [y0, y1])
    let g := guessQ B r2 r1 r0 y1 y0
    W / Y ≤ g ∧ g ≤ W / Y + 1 ∧ g < B := by
  intro W Y g
  replace hW : W < B * Y := hW
  -- decompose W and Y at k = B ^ (length of the low digits)
  have hYd : Y = val B ylow + B ^ ylow.length * (y0 + B * y1) := by
    simp [Y, val_append]
  have hWd : W = val B wlow + B ^ ylow.length * (r0 + B * (r1 + B * r2)) := by
    simp [W, val_append, hlen]
  generalize hk : B ^ ylow.length = k at hYd hWd
  have hkpos : 0 < k := by rw [← hk]; exact Nat.pow_pos hB
  have hYl : val B ylow < k := by rw [← hk]; exact val_lt_pow hyl
  have hWl : val B wlow < k := by rw [← hk, ← hlen]; exact val_lt_pow hwl
  have hYpos : 0 < Y := by
    have : k * 1 ≤ k * (y0 + B * y1) := Nat.mul_le_mul_left k (by
      have : B * 1 ≤ B * y1 := Nat.mul_le_mul_left B hy1pos
      omega)
    omega
  -- basic facts about q* = W / Y
  generalize hqs : W / Y = qs
  have hF2 : qs * Y ≤ W := by rw [← hqs]; exact Nat.div_mul_le_self W Y
  have hF3 : W < Y * (qs + 1) := by rw [← hqs]; exact Nat.lt_mul_div_succ W hYpos
  have hF1 : qs < B := by
    rw [← hqs, Nat.div_lt_iff_lt_mul hYpos]; exact hW
  -- k * B * y1 ≤ Y and Y < k * B * (y1 + 1)
  have hY1 : k * (B * y1) ≤ Y := by
    have : k * (y0 + B * y1) = k * y0 + k * (B * y1) := Nat.mul_add _ _ _
    omega
  have hY2 : Y < k * (B * (y1 + 1)) := by
    have h1 : k * (y0 + 1) ≤ k * B := Nat.mul_le_mul_left k hy0
    rw [Nat.mul_succ] at h1
    have h2 : k * (y0 + B * y1) = k * y0 + k * (B * y1) := Nat.mul_add _ _ _
    have h3 : k * (B * (y1 + 1)) = k * (B * y1) + k * B := by
      rw [Nat.mul_add B, Nat.mul_one, Nat.mul_add]
    omega
  -- r2 ≤ y1, from W < B * Y
  have hr2y1 : r2 ≤ y1 := by
    have h1 : k * (B * (B * r2)) ≤ W := by
      have : k * (r0 + B * (r1 + B * r2))
          = k * r0 + k * (B * r1) + k * (B * (B * r2)) := by nat_omega
      omega
    have h2 : B * Y < B * (k * (B * (y1 + 1))) := (Nat.mul_lt_mul_left hB).2 hY2
    have h3 : k * (B * (B * r2)) < k * (B * (B * (y1 + 1))) := by
      have : B * (k * (B * (y1 + 1))) = k * (B * (B * (y1 + 1))) := by nat_omega
      omega
    have h4 := Nat.lt_of_mul_lt_mul_left h3
    have h5 := Nat.lt_of_mul_lt_mul_left h4
    have h6 := Nat.lt_of_mul_lt_mul_left h5
    omega
  -- the first estimate is a digit and no less than q*
  have hs : guessStart B r2 r1 y1 < B ∧ qs ≤ guessStart B r2 r1 y1 := by
    unfold guessStart
    split
    · exact ⟨by omega, by omega⟩
    · rename_i hne
      have hlt : r2 < y1 := by omega
      constructor
      · rw [Nat.div_lt_iff_lt_mul hy1pos]
        have : (r2 + 1) * B ≤ y1 * B := Nat.mul_le_mul_right B hlt
        rw [Nat.succ_mul] at this
        rw [Nat.mul_comm B y1]
        omega
      · rw [Nat.le_div_iff_mul_le hy1pos]
        -- qs * y1 * (k * B) ≤ qs * Y ≤ W < (r2 * B + r1 + 1) * (k * B)
        have h1 : qs * (k * (B * y1)) ≤ qs * Y := Nat.mul_le_mul_left qs hY1
        have h2 : W < (k * B) * (r2 * B + r1 + 1) := by
          have hr0k : k * (r0 + 1) ≤ k * B := Nat.mul_le_mul_left k hr0
          rw [Nat.mul_succ] at hr0k
          have : k * (r0 + B * (r1 + B * r2))
              = k * r0 + (k * B) * (r2 * B + r1) := by nat_omega
          have : (k * B) * (r2 * B + r1 + 1) = (k * B) * (r2 * B + r1) + k * B :=
            by rw [Nat.mul_add, Nat.mul_one]
          omega
        have h3 : (k * B) * (qs * y1) < (k * B) * (r2 * B + r1 + 1) := by
          have : qs * (k * (B * y1)) = (k * B) * (qs * y1) := by nat_omega
          omega
        have := Nat.lt_of_mul_lt_mul_left h3
        omega
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨g1, g2, g3⟩ :=
    refine_spec hB hr2 hr1 hr0 hy1 hy0 (guessStart B r2 r1 y1) hs1
  -- q* passes the loop's test, so the estimate stays at least q*
  have hqs3 : qs * (y0 + B * y1) ≤ r0 + B * (r1 + B * r2) := by
    have h1 : k * (qs * (y0 + B * y1)) ≤ qs * Y := by
      have : qs * Y = qs * val B ylow + k * (qs * (y0 + B * y1)) := by
        rw [hYd]; nat_omega
      omega
    have h2 : W < k * (r0 + B * (r1 + B * r2) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have h3 : k * (qs * (y0 + B * y1)) < k * (r0 + B * (r1 + B * r2) + 1) := by
      omega
    have := Nat.lt_of_mul_lt_mul_left h3
    omega
  have hlow : qs ≤ g := g3 qs hs2 hqs3
  refine ⟨hlow, ?_, by show refine B r2 r1 r0 y1 y0 _ < B; omega⟩
  -- the estimate is at most q* + 1
  have hg : g = refine B r2 r1 r0 y1 y0 (guessStart B r2 r1 y1) := rfl
  rw [← hg] at g1 g2
  have hgB : g < B := by omega
  have hgY : g * val B ylow < Y := by
    have h1 : g * val B ylow ≤ g * k := Nat.mul_le_mul_left g (by omega)
    have h2 : g * k < B * k := (Nat.mul_lt_mul_right hkpos).2 hgB
    have h3 : B * k ≤ k * (B * y1) := by
      have : B * 1 ≤ B * y1 := Nat.mul_le_mul_left B hy1pos
      have := Nat.mul_le_mul_left k this
      nat_omega
    omega
  have hgW : g * Y < W + Y := by
    have h1 : g * Y = g * val B ylow + k * (g * (y0 + B * y1)) := by
      rw [hYd]; nat_omega
    have h2 : k * (g * (y0 + B * y1)) ≤ k * (r0 + B * (r1 + B * r2)) :=
      Nat.mul_le_mul_left k g2
    omega
  rcases Nat.lt_or_ge g (qs + 2) with h | h
  · omega
  · exfalso
    have h1 : (qs + 2) * Y ≤ g * Y := Nat.mul_le_mul_right Y h
    have h2 : (qs + 2) * Y = Y * (qs + 1) + Y := by nat_omega
    omega

end BigIntDiv
