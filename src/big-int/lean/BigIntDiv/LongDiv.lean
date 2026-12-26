import BigIntDiv.GuessQ

/-!
# `digit_div (r, y, yl, q, ql)`: long division

The C function divides the `yl + ql` digits of `r` by the `yl` digits of
`y` in place: for `i = ql - 1` down to `0`, the window `r[i..i+yl]` yields
quotient digit `q[i]`, and the window becomes the remainder.  Here the
dividend is split into its `ql` low digits and its `yl` high digits, and
the windows are formed from the lowest unprocessed digit and the previous
remainder, which is the same: after each step the window's top digit
`r[i+yl]` is zero (`step_spec`) and the next window is `r[i-1..i-1+yl]`.
-/

namespace BigIntDiv

/-- If `a` and `b` are both less than `m` and agree modulo `m`, they are
equal. -/
theorem eq_of_lt_of_add_mul {a b m x y : Nat} (ha : a < m) (hb : b < m)
    (h : a + m * x = b + m * y) : a = b := by
  have h1 : (a + m * x) % m = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have h2 : (b + m * y) % m = b := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  rw [← h1, ← h2, h]

/-- Splitting off the two most significant digits. -/
theorem split_top2 (l : List Nat) (m : Nat) (h : l.length = m + 2) :
    l = l.take m ++ [l.getD m 0, l.getD (m + 1) 0] := by
  conv => lhs; rw [← List.take_append_drop m l]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_of_length_le (by omega)]
  simp [List.getD, *]

/-- Splitting off the three most significant digits. -/
theorem split_top3 (l : List Nat) (m : Nat) (h : l.length = m + 3) :
    l = l.take m ++ [l.getD m 0, l.getD (m + 1) 0, l.getD (m + 2) 0] := by
  conv => lhs; rw [← List.take_append_drop m l]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
  simp [List.getD, *]

theorem getD_lt {B : Nat} {l : List Nat} (hB : 0 < B) (h : Digits B l) (i : Nat) :
    l.getD i 0 < B := by
  unfold List.getD
  cases hi : l[i]? with
  | none => simpa using hB
  | some x => exact h x (List.mem_of_getElem? hi)

/-- One iteration of `digit_div (r, y, yl, q, ql)` on the window `w =
r[i..i+yl]` (`yl + 1` digits): `qh = guess_q (r + yl, y + yl - 1)`; if
`multiply_and_subtract (r, y, yl, qh)` returns 0, then `--qh` and
`add_back (r, y, yl)`.  Returns `qh` and the new window. -/
def step (B : Nat) (y w : List Nat) : Nat × List Nat :=
  let n := y.length
  let qh := guessQ B (w.getD n 0) (w.getD (n - 1) 0) (w.getD (n - 2) 0)
    (y.getD (n - 1) 0) (y.getD (n - 2) 0)
  let m := mulSub B qh w y
  if m.2 = 0 then (qh - 1, addBack B m.1 y) else (qh, m.1)

/-- A divisor of at least two digits whose most significant digit is not
zero. -/
structure Divisor (B : Nat) (y : List Nat) : Prop where
  two : 2 ≤ y.length
  digits : Digits B y
  lead : 0 < y.getD (y.length - 1) 0

theorem Divisor.pos {B : Nat} {y : List Nat} (hy : Divisor B y) :
    B ^ (y.length - 1) ≤ val B y := by
  have h2 := hy.two
  have h := split_top2 y (y.length - 2) (by omega)
  have h1 : y.length - 2 + 1 = y.length - 1 := by omega
  rw [h1] at h
  have hv : val B y = val B (y.take (y.length - 2))
      + B ^ (y.length - 2) * (y.getD (y.length - 2) 0 + B * y.getD (y.length - 1) 0) := by
    conv => lhs; rw [h]
    rw [val_append]
    simp [List.length_take]
  have hl := hy.lead
  have hp : B ^ (y.length - 1) = B ^ (y.length - 2) * B := by
    rw [← Nat.pow_succ]; congr 1; omega
  have h3 : B ^ (y.length - 2) * (B * 1) ≤
      B ^ (y.length - 2) * (B * y.getD (y.length - 1) 0) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl)
  rw [hv, hp]
  nat_omega

theorem Divisor.val_pos {B : Nat} {y : List Nat} (hB : 0 < B) (hy : Divisor B y) :
    0 < val B y := by
  have := hy.pos
  have : 0 < B ^ (y.length - 1) := Nat.pow_pos hB
  omega

/-- The window yields the quotient digit `W / Y`, its low `yl` digits
become `W % Y`, and its top digit becomes zero. -/
theorem step_spec {B : Nat} (hB : 0 < B) {y w : List Nat} (hy : Divisor B y)
    (hwl : w.length = y.length + 1) (hw : Digits B w)
    (hW : val B w < B * val B y) :
    let s := step B y w
    s.1 = val B w / val B y ∧ s.1 < B ∧
    val B (s.2.take y.length) = val B w % val B y ∧
    (s.2.take y.length).length = y.length ∧ Digits B (s.2.take y.length) ∧
    val B (s.2.drop y.length) = 0 := by
  intro s
  have h2 := hy.two
  -- the top digits that guess_q reads
  have hys := split_top2 y (y.length - 2) (by omega)
  have hws := split_top3 w (y.length - 2) (by omega)
  have e1 : y.length - 2 + 1 = y.length - 1 := by omega
  have e2 : y.length - 2 + 2 = y.length := by omega
  rw [e1] at hys hws
  rw [e2] at hws
  have hlen : (w.take (y.length - 2)).length = (y.take (y.length - 2)).length := by
    simp [List.length_take]; omega
  have hW' : val B (w.take (y.length - 2) ++
        [w.getD (y.length - 2) 0, w.getD (y.length - 1) 0, w.getD y.length 0])
      < B * val B (y.take (y.length - 2) ++
        [y.getD (y.length - 2) 0, y.getD (y.length - 1) 0]) := by
    rw [← hys, ← hws]; exact hW
  have hg := guessQ_bounds hB hlen (hy.digits.take _) (hw.take _)
    (getD_lt hB hy.digits _) (getD_lt hB hy.digits _) (getD_lt hB hw _)
    (getD_lt hB hw _) (getD_lt hB hw _) hy.lead hW'
  simp only at hg
  rw [← hys, ← hws] at hg
  obtain ⟨g1, g2, g3⟩ := hg
  have hsd : s = (let m := mulSub B (guessQ B (w.getD y.length 0)
        (w.getD (y.length - 1) 0) (w.getD (y.length - 2) 0)
        (y.getD (y.length - 1) 0) (y.getD (y.length - 2) 0)) w y
      if m.2 = 0 then (guessQ B (w.getD y.length 0) (w.getD (y.length - 1) 0)
        (w.getD (y.length - 2) 0) (y.getD (y.length - 1) 0)
        (y.getD (y.length - 2) 0) - 1, addBack B m.1 y)
      else (guessQ B (w.getD y.length 0) (w.getD (y.length - 1) 0)
        (w.getD (y.length - 2) 0) (y.getD (y.length - 1) 0)
        (y.getD (y.length - 2) 0), m.1)) := rfl
  generalize guessQ B (w.getD y.length 0) (w.getD (y.length - 1) 0)
    (w.getD (y.length - 2) 0) (y.getD (y.length - 1) 0) (y.getD (y.length - 2) 0) = g
    at g1 g2 g3 hsd
  dsimp only at hsd
  have hYpos := hy.val_pos hB
  have hYlt : val B y < B ^ y.length := val_lt_pow hy.digits
  obtain ⟨ml, md, mok, mbor⟩ := mulSub_spec (q := g) hB g3 hwl hw hy.digits
  generalize hm : (mulSub B g w y).1 = m at ml md mok mbor hsd
  generalize hc : (mulSub B g w y).2 = c at mok mbor hsd
  have hml : m.length = y.length + 1 := by rw [ml, hwl]
  have hsplit := val_take_drop B y.length m
  rw [List.length_take, hml, Nat.min_eq_left (by omega)] at hsplit
  generalize hY : val B y = Y at *
  generalize hWv : val B w = W at *
  have hdm : W / Y * Y + W % Y = W := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod W Y
  have hmodlt := Nat.mod_lt W hYpos
  have hF3 : W < Y * (W / Y + 1) := Nat.lt_mul_div_succ W hYpos
  have hF2 : W / Y * Y ≤ W := Nat.div_mul_le_self W Y
  -- omega does not take facts with a division by a variable
  generalize W / Y = Q at *
  generalize W % Y = R at *
  rcases Nat.lt_or_ge W (g * Y) with hb | hb
  · -- the estimate was one too large: multiply_and_subtract borrows
    obtain ⟨c0, cv⟩ := mbor hb
    have hgq : g = Q + 1 := by
      rcases Nat.lt_or_ge g (Q + 1) with h | h
      · exfalso
        have : g * Y ≤ (Q) * Y := Nat.mul_le_mul_right Y (by omega)
        omega
      · omega
    rw [hsd, c0, if_pos rfl]
    dsimp only
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
    · -- add_back: the low digits of the window plus Y, modulo B ^ yl
      obtain ⟨av, al, ad⟩ := addBackAux_spec hB y (m.take y.length) 0
        (by rw [List.length_take, hml]; omega)
      rw [hY] at av
      have htk : (addBack B m y).take y.length = (addBackAux B 0 (m.take y.length) y).1 := by
        unfold addBack
        rw [List.take_append_of_le_length (by simp [al]), List.take_of_length_le
          (by simp [al])]
      rw [htk]
      have hlow := val_lt_pow ad
      rw [al] at hlow
      have hpow : B ^ (y.length + 1) = B ^ y.length * B := Nat.pow_succ ..
      rw [hwl, hpow] at cv
      have hgY : g * Y = Q * Y + Y := by rw [hgq, Nat.succ_mul]
      apply eq_of_lt_of_add_mul (m := B ^ y.length)
        (x := (addBackAux B 0 (m.take y.length) y).2 + val B (m.drop y.length))
        (y := B) hlow (Nat.lt_trans hmodlt hYlt)
      nat_omega
    · have al := (addBackAux_spec hB y (m.take y.length) 0
        (by rw [List.length_take, hml]; omega)).2.1
      simp only [addBack, List.length_take, List.length_append, List.length_cons,
        List.length_nil, al]
      omega
    · apply Digits.take
      unfold addBack
      exact Digits.append (addBackAux_spec hB y (m.take y.length) 0
        (by rw [List.length_take, hml]; omega)).2.2
        (Digits.cons hB (Digits.nil B))
    · have al := (addBackAux_spec hB y (m.take y.length) 0
        (by rw [List.length_take, hml]; omega)).2.1
      unfold addBack
      rw [List.drop_append_of_le_length (by simp [al]), List.drop_of_length_le
        (by simp [al])]
      simp
  · -- no borrow: the estimate was exact
    obtain ⟨c1, cv⟩ := mok hb
    have hgq : g = Q := by
      rcases Nat.lt_or_ge (Q) g with h | h
      · exfalso
        have : (Q + 1) * Y ≤ g * Y := Nat.mul_le_mul_right Y h
        rw [Nat.succ_mul] at this
        have : Y * (Q + 1) = Q * Y + Y := by rw [Nat.mul_succ, Nat.mul_comm]
        omega
      · omega
    rw [hsd, c1, if_neg Nat.one_ne_zero]
    dsimp only
    -- val m = W - g * Y = W % Y < B ^ yl, so the top digit is zero
    have hvm : val B m = R := by
      rw [hgq] at cv
      omega
    have htop : val B (m.drop y.length) = 0 := by
      rcases Nat.eq_zero_or_pos (val B (m.drop y.length)) with h | h
      · exact h
      · exfalso
        have : B ^ y.length * 1 ≤ B ^ y.length * val B (m.drop y.length) :=
          Nat.mul_le_mul_left _ h
        omega
    refine ⟨hgq, g3, ?_, by rw [List.length_take, hml]; omega, md.take _, htop⟩
    rw [htop, Nat.mul_zero, Nat.add_zero] at hsplit
    omega

/-- `digit_div (r, y, yl, q, ql)`: `low` holds the `ql` least significant
digits of the dividend and `top` its `yl` most significant ones.  The digits
of `low` are processed from the most significant down.  Returns the
quotient digits `q[0..ql-1]` and the remainder `r[0..yl-1]`. -/
def longDiv (B : Nat) (y : List Nat) : List Nat → List Nat → List Nat × List Nat
  | [], top => ([], top)
  | d :: ds, top =>
    let r := longDiv B y ds top
    let s := step B y (d :: r.2)
    (s.1 :: r.1, s.2.take y.length)

theorem longDiv_spec {B : Nat} (hB : 0 < B) {y : List Nat} (hy : Divisor B y) :
    ∀ (low top : List Nat), Digits B low → Digits B top →
      top.length = y.length → val B top < val B y →
      let r := longDiv B y low top
      val B (low ++ top) = val B r.1 * val B y + val B r.2 ∧
      val B r.2 < val B y ∧ r.2.length = y.length ∧ Digits B r.2 ∧
      Digits B r.1 ∧ r.1.length = low.length := by
  intro low
  induction low with
  | nil =>
    intro top _ ht hl hv
    simp [longDiv, ht, hl, hv, Digits.nil]
  | cons d ds ih =>
    intro top hlow ht hl hv
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih top hlow.tail ht hl hv
    simp only [longDiv]
    generalize hr : longDiv B y ds top = r at *
    have hd := hlow.head
    have hwin : val B (d :: r.2) < B * val B y := by
      simp only [val_cons]
      have : B * (val B r.2 + 1) ≤ B * val B y := Nat.mul_le_mul_left B i2
      nat_omega
    obtain ⟨s1, s2, s3, s4, s5, _⟩ :=
      step_spec hB hy (by simp [i3]) (Digits.cons hd i4) hwin
    refine ⟨?_, ?_, s4, s5, Digits.cons s2 i5, by simp [i6]⟩
    · rw [s3, s1]
      simp only [List.cons_append, val_cons]
      rw [i1]
      have hdm := Nat.div_add_mod (val B (d :: r.2)) (val B y)
      simp only [val_cons] at hdm
      nat_omega
    · rw [s3]
      exact Nat.mod_lt _ (hy.val_pos hB)

end BigIntDiv
