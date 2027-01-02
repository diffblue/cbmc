import BigIntDiv.LongDiv

/-!
# `BigInt::div (x, y)`

`BigInt` stores a sign (`positive`) and a magnitude, a digit string without
leading zeros (`digit[0..length-1]`).  `div` follows `BigInt::div` in
`bigint.cc` case by case, and `div_spec` shows that, for a divisor other
than zero, the quotient `q` and the remainder `r` satisfy `x = q * y + r`
and `|r| < |y|`, and that `r` is zero or has the sign of `x` (truncating
division).
-/

namespace BigIntDiv

/-- A `BigInt`: `digits` is `digit[0..length-1]`, least significant
first. -/
structure BigInt where
  digits : List Nat
  positive : Bool

/-- The digits are digits and the most significant one is not zero (the
invariant that `BigInt::adjust()` establishes). -/
def Normal (B : Nat) (l : List Nat) : Prop :=
  Digits B l ∧ (l = [] ∨ 0 < l.getD (l.length - 1) 0)

/-- The magnitude. -/
def BigInt.mag (B : Nat) (x : BigInt) : Nat := val B x.digits

/-- The value. -/
def BigInt.toInt (B : Nat) (x : BigInt) : Int :=
  if x.positive then (x.mag B : Int) else -(x.mag B : Int)

/-! ## Helpers: `ucompare`, `adjust` and `assign` -/

/-- `BigInt::ucompare (b)`: compare the lengths, then `digit_cmp`. -/
def ucompare (x y : BigInt) : Ordering :=
  if x.digits.length < y.digits.length then .lt
  else if x.digits.length > y.digits.length then .gt
  else digitCmp x.digits y.digits

/-- `BigInt::adjust()`: drop the most significant zero digits. -/
def strip : List Nat → List Nat
  | [] => []
  | d :: ds =>
    match strip ds with
    | [] => if d = 0 then [] else [d]
    | r => d :: r

/-- `if (al && a[al - 1] == 0) --al;`: drop one most significant zero. -/
def dropLastZero (l : List Nat) : List Nat :=
  if l.getD (l.length - 1) 0 = 0 then l.dropLast else l

/-- `digit_set (ullong_t, ...)` as used by `BigInt::assign (ullong_t)`: the
digits of `n`, least significant first. -/
def ofNat (B : Nat) (n : Nat) : List Nat :=
  if h : n = 0 ∨ B < 2 then [] else
    have : n / B < n := Nat.div_lt_self (by omega) (by omega)
    n % B :: ofNat B (n / B)

theorem split_top1 (l : List Nat) (h : l ≠ []) :
    l = l.take (l.length - 1) ++ [l.getD (l.length - 1) 0] := by
  have hl : l.length = (l.length - 1) + 1 := by
    have : l.length ≠ 0 := fun h' => h (List.eq_nil_of_length_eq_zero h')
    omega
  have hlt : l.length - 1 < l.length := by omega
  conv => lhs; rw [← List.take_append_drop (l.length - 1) l]
  congr 1
  rw [List.drop_eq_getElem_cons hlt, List.drop_of_length_le (by omega)]
  simp [List.getD, List.getElem?_eq_getElem hlt]

theorem Normal.pow_le {B : Nat} {l : List Nat} (h : Normal B l) (hne : l ≠ []) :
    B ^ (l.length - 1) ≤ val B l := by
  rcases h.2 with h' | h'
  · exact absurd h' hne
  · have := pow_le_val (B := B) (l := l.take (l.length - 1)) _ h'
    rw [← split_top1 l hne] at this
    simpa [List.length_take] using this

theorem val_strip (B : Nat) (l : List Nat) : val B (strip l) = val B l := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    simp only [strip]
    cases h : strip ds with
    | nil =>
      rw [h] at ih
      by_cases hd : d = 0
      · simp [hd, ← ih]
      · simp [hd, ← ih]
    | cons r rs =>
      rw [h] at ih
      simp only [val_cons, ih]

theorem strip_digits {B : Nat} {l : List Nat} (h : Digits B l) :
    Digits B (strip l) := by
  induction l with
  | nil => exact Digits.nil B
  | cons d ds ih =>
    simp only [strip]
    have ih' := ih h.tail
    cases hs : strip ds with
    | nil =>
      by_cases hd : d = 0
      · simp only [hd, if_true]; exact Digits.nil B
      · simp only [hd, if_false]; exact Digits.cons h.head (Digits.nil B)
    | cons r rs =>
      rw [hs] at ih'
      exact Digits.cons h.head ih'

theorem val_dropLastZero (B : Nat) (l : List Nat) :
    val B (dropLastZero l) = val B l := by
  unfold dropLastZero
  split
  · rename_i h
    rcases List.eq_nil_or_concat l with hl | ⟨L, b, hl⟩
    · subst hl; rfl
    · rw [List.concat_eq_append] at hl
      subst hl
      have hb : (L ++ [b]).getD ((L ++ [b]).length - 1) 0 = b := by
        simp [List.getD]
      rw [hb] at h
      subst h
      rw [List.dropLast_concat, val_append_zero]
  · rfl

theorem ofNat_spec {B : Nat} (hB : 2 ≤ B) (n : Nat) :
    val B (ofNat B n) = n ∧ Digits B (ofNat B n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold ofNat
    split
    · rename_i h
      exact ⟨by simp only [val_nil]; omega, Digits.nil B⟩
    · rename_i h
      have hlt : n / B < n := Nat.div_lt_self (by omega) (by omega)
      obtain ⟨i1, i2⟩ := ih (n / B) hlt
      refine ⟨?_, Digits.cons (Nat.mod_lt _ (by omega)) i2⟩
      simp only [val_cons, i1]
      exact Nat.mod_add_div n B

/-! ## Normal digit strings -/

theorem top_cons (d : Nat) {l : List Nat} (h : l ≠ []) :
    (d :: l).getD ((d :: l).length - 1) 0 = l.getD (l.length - 1) 0 := by
  cases l with
  | nil => exact absurd rfl h
  | cons e es => simp [List.getD] <;> rfl

theorem Normal.nil (B : Nat) : Normal B [] := ⟨Digits.nil B, Or.inl rfl⟩

theorem Normal.single {B d : Nat} (hd : 0 < d) (hdB : d < B) : Normal B [d] :=
  ⟨Digits.cons hdB (Digits.nil B), Or.inr (by simpa [List.getD] using hd)⟩

theorem Normal.cons {B d : Nat} {l : List Nat} (hd : d < B) (h : Normal B l)
    (hne : l ≠ []) : Normal B (d :: l) := by
  refine ⟨Digits.cons hd h.1, Or.inr ?_⟩
  rw [top_cons d hne]
  rcases h.2 with h' | h'
  · exact absurd h' hne
  · exact h'

theorem Normal.tail {B d : Nat} {l : List Nat} (h : Normal B (d :: l))
    (hne : l ≠ []) : Normal B l := by
  refine ⟨h.1.tail, Or.inr ?_⟩
  rcases h.2 with h' | h'
  · cases h'
  · rwa [top_cons d hne] at h'

/-- `adjust()` leaves no most significant zero digit. -/
theorem strip_normal {B : Nat} {l : List Nat} (h : Digits B l) :
    Normal B (strip l) := by
  induction l with
  | nil => exact Normal.nil B
  | cons d ds ih =>
    have ih' := ih h.tail
    simp only [strip]
    cases hs : strip ds with
    | nil =>
      by_cases hd : d = 0
      · simp only [hd, if_true]; exact Normal.nil B
      · simp only [hd, if_false]; exact Normal.single (by omega) h.head
    | cons r rs =>
      rw [hs] at ih'
      exact Normal.cons h.head ih' (by simp)

theorem strip_of_normal {B : Nat} {l : List Nat} (h : Normal B l) :
    strip l = l := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    cases ds with
    | nil =>
      have hd : d ≠ 0 := by
        rcases h.2 with h' | h'
        · cases h'
        · simp [List.getD] at h'; omega
      simp [strip, hd]
    | cons e es =>
      rw [strip.eq_2, ih (h.tail (by simp))]

theorem dropLastZero_of_normal {B : Nat} {l : List Nat} (h : Normal B l) :
    dropLastZero l = l := by
  unfold dropLastZero
  rcases h.2 with h' | h'
  · subst h'; rfl
  · rw [if_neg (by omega)]

theorem strip_append_zero (l : List Nat) : strip (l ++ [0]) = strip l := by
  induction l with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append, strip, ih]

theorem strip_dropLastZero (l : List Nat) : strip (dropLastZero l) = strip l := by
  unfold dropLastZero
  split
  · rename_i h
    rcases List.eq_nil_or_concat l with hl | ⟨L, b, hl⟩
    · subst hl; rfl
    · rw [List.concat_eq_append] at hl
      subst hl
      have hb : b = 0 := by simpa [List.getD] using h
      subst hb
      rw [List.dropLast_concat, strip_append_zero]
  · rfl

/-- If dropping one most significant zero digit leaves none, `adjust()` and
`if (al && a[al - 1] == 0) --al;` agree. -/
theorem strip_eq_dropLastZero {B : Nat} {l : List Nat}
    (h : Normal B (dropLastZero l)) : strip l = dropLastZero l := by
  rw [← strip_dropLastZero, strip_of_normal h]

theorem ofNat_normal {B : Nat} (hB : 2 ≤ B) (n : Nat) : Normal B (ofNat B n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold ofNat
    split
    · exact Normal.nil B
    · rename_i h
      have hlt : n / B < n := Nat.div_lt_self (by omega) (by omega)
      have hd : n % B < B := Nat.mod_lt _ (by omega)
      by_cases h0 : n / B = 0
      · have hnB : n < B := by
          rcases Nat.lt_or_ge n B with h' | h'
          · exact h'
          · exfalso
            have : 1 ≤ n / B := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
            omega
        have he : ofNat B (n / B) = [] := by rw [h0]; unfold ofNat; simp
        rw [he, Nat.mod_eq_of_lt hnB]
        exact Normal.single (by omega) hnB
      · have hne : ofNat B (n / B) ≠ [] := by
          intro he
          have := (ofNat_spec hB (n / B)).1
          rw [he, val_nil] at this
          omega
        exact Normal.cons hd (ih (n / B) hlt) hne

/-- For normal digit strings, `ucompare` compares the magnitudes. -/
theorem ucompare_eq {B : Nat} (hB : 0 < B) {x y : BigInt} (hx : Normal B x.digits)
    (hy : Normal B y.digits) : ucompare x y = compare (x.mag B) (y.mag B) := by
  unfold ucompare BigInt.mag
  have hxl := val_lt_pow hx.1
  have hyl := val_lt_pow hy.1
  split
  · rename_i h
    have hne : y.digits ≠ [] := by
      intro h'; rw [h'] at h; simp at h
    have h1 := hy.pow_le hne
    have h2 : B ^ x.digits.length ≤ B ^ (y.digits.length - 1) :=
      Nat.pow_le_pow_right hB (by omega)
    exact (Nat.compare_eq_lt.mpr (by omega)).symm
  · split
    · rename_i _ h
      have hne : x.digits ≠ [] := by
        intro h'; rw [h'] at h; simp at h
      have h1 := hx.pow_le hne
      have h2 : B ^ y.digits.length ≤ B ^ (x.digits.length - 1) :=
        Nat.pow_le_pow_right hB (by omega)
      exact (Nat.compare_eq_gt.mpr (by omega)).symm
    · exact digitCmp_eq_compare _ _ (by omega) hx.1 hy.1

/-! ## `BigInt::div` -/

/-- `normalisation_scale (leading_digit)`: `base / (leading_digit + 1)`. -/
def scale (B lead : Nat) : Nat := B / (lead + 1)

/-- The general case of `BigInt::div`, for a divisor of at least two
digits: scale, `digit_div (a, b, bl, q, ql)`, unscale the remainder.
Returns the digits of the quotient (before `adjust()`) and of the
remainder. -/
def divLong (B : Nat) (xd yd : List Nat) : List Nat × List Nat :=
  let s := scale B (yd.getD (yd.length - 1) 0)
  -- if ((a[al] = digit_mul (a, al, scale)) != 0) ++al; digit_mul (b, bl, scale);
  let ab : List Nat × List Nat :=
    if s ≠ 1 then
      let ma := mulDigit B s xd
      (if ma.2 ≠ 0 then ma.1 ++ [ma.2] else ma.1, (mulDigit B s yd).1)
    else (xd, yd)
  -- if (a[al-1] >= b[bl-1]) a[al++] = 0;
  let a := if ab.2.getD (ab.2.length - 1) 0 ≤ ab.1.getD (ab.1.length - 1) 0
    then ab.1 ++ [0] else ab.1
  let b := ab.2
  let ql := a.length - b.length
  let r := longDiv B b (a.take ql) (a.drop ql)
  -- for (al = bl; al && a[al - 1] == 0; --al); digit_div (a, al, scale);
  -- if (al && a[al - 1] == 0) --al;
  let rem := strip r.2
  let rem := if s ≠ 1 then (divDigit B s rem).1 else rem
  (r.1, dropLastZero rem)

/-- `BigInt::div (x, y)` for `y` other than zero.  `small` is
`BigInt::small`: `x.is_ulong()` is `x.length <= small`, and then the C code
divides in `ullong_t`, i.e. exactly. -/
def div (B small : Nat) (x y : BigInt) : BigInt × BigInt :=
  match ucompare x y with
  | .lt => (⟨[], true⟩, x)
  | .eq => (⟨[1], x.positive == y.positive⟩, ⟨[], true⟩)
  | .gt =>
    let qr : List Nat × List Nat :=
      if x.digits.length ≤ small then
        (ofNat B (val B x.digits / val B y.digits),
         ofNat B (val B x.digits % val B y.digits))
      else if y.digits.length = 1 then
        let r := divDigit B (y.digits.getD 0 0) x.digits
        (r.1, if r.2 = 0 then [] else [r.2])
      else divLong B x.digits y.digits
    let q := strip qr.1
    (⟨q, q.length == 0 || x.positive == y.positive⟩,
     ⟨qr.2, qr.2.length == 0 || x.positive⟩)

/-! ## Correctness of the magnitudes -/

/-- The top digit of a string of `n` digits whose value is at least
`B ^ (n - 1)` is not zero. -/
theorem top_pos {B : Nat} {l : List Nat} (hl : Digits B l) (hne : l ≠ [])
    (h : B ^ (l.length - 1) ≤ val B l) : 0 < l.getD (l.length - 1) 0 := by
  have hs := split_top1 l hne
  have hv : val B l = val B (l.take (l.length - 1))
      + B ^ (l.length - 1) * l.getD (l.length - 1) 0 := by
    conv => lhs; rw [hs]
    rw [val_append]
    simp [List.length_take]
  have hlow := val_lt_pow (hl.take (l.length - 1))
  simp only [List.length_take] at hlow
  rw [Nat.min_eq_left (by omega)] at hlow
  rcases Nat.eq_zero_or_pos (l.getD (l.length - 1) 0) with h0 | h0
  · rw [h0, Nat.mul_zero] at hv; omega
  · exact h0

/-- Dividing a normal digit string by a digit `d ≤ B` leaves at most one most
significant zero digit: `digit_div (a, al, scale); if (al && a[al - 1] == 0)
--al;` is normal. -/
theorem normal_dropLastZero_divDigit {B d : Nat} (hd : 0 < d) (hdB : d ≤ B)
    {m : List Nat} (hm : Normal B m) :
    Normal B (dropLastZero (divDigit B d m).1) := by
  have hql : (divDigit B d m).1.length = m.length := divDigit_length B d m
  have hqd : Digits B (divDigit B d m).1 := divDigit_digits hd hm.1
  obtain ⟨s1, s2⟩ := divDigit_spec (B := B) hd m
  generalize (divDigit B d m).1 = q at hql hqd s1
  generalize (divDigit B d m).2 = rem at s1 s2
  unfold dropLastZero
  split
  · rename_i htop
    rcases List.eq_nil_or_concat q with h0 | ⟨q', b, hq'⟩
    · subst h0; exact Normal.nil B
    · rw [List.concat_eq_append] at hq'
      subst hq'
      have hb : b = 0 := by simpa [List.getD] using htop
      subst hb
      rw [List.dropLast_concat]
      by_cases hq'0 : q' = []
      · rw [hq'0]; exact Normal.nil B
      · refine ⟨hqd.left, Or.inr (top_pos hqd.left hq'0 ?_)⟩
        -- B ^ q'.length ≤ val m < d * (val q' + 1) ≤ B * (val q' + 1)
        have hmne : m ≠ [] := by
          intro h; rw [h] at hql; simp at hql
        have hp := hm.pow_le hmne
        simp only [List.length_append, List.length_singleton] at hql
        rw [← hql, Nat.add_sub_cancel, ← s1, val_append_zero] at hp
        have hk : q'.length = (q'.length - 1) + 1 := by
          have : q'.length ≠ 0 := fun h => hq'0 (List.eq_nil_of_length_eq_zero h)
          omega
        rw [hk, Nat.pow_succ] at hp
        have h1 : d * (val B q' + 1) ≤ B * (val B q' + 1) := Nat.mul_le_mul_right _ hdB
        have h2 : B ^ (q'.length - 1) * B < B * (val B q' + 1) := by nat_omega
        rw [Nat.mul_comm] at h2
        exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h2)
  · rename_i htop
    exact ⟨hqd, Or.inr (by omega)⟩

/-- Of two digit strings of the same length, the one with the smaller top
digit denotes the smaller number. -/
theorem val_lt_of_top_lt {B : Nat} {l m : List Nat} (hl : Digits B l)
    (hlen : l.length = m.length) (hne : l ≠ [])
    (h : l.getD (l.length - 1) 0 < m.getD (m.length - 1) 0) :
    val B l < val B m := by
  have hmne : m ≠ [] := by
    intro h'; rw [h'] at hlen; exact hne (List.eq_nil_of_length_eq_zero hlen)
  have hvl : val B l = val B (l.take (l.length - 1))
      + B ^ (l.length - 1) * l.getD (l.length - 1) 0 := by
    conv => lhs; rw [split_top1 l hne]
    rw [val_append]; simp [List.length_take]
  have hvm : val B m = val B (m.take (m.length - 1))
      + B ^ (m.length - 1) * m.getD (m.length - 1) 0 := by
    conv => lhs; rw [split_top1 m hmne]
    rw [val_append]; simp [List.length_take]
  have hlow := val_lt_pow (hl.take (l.length - 1))
  simp only [List.length_take] at hlow
  rw [Nat.min_eq_left (by omega)] at hlow
  have : B ^ (l.length - 1) * (l.getD (l.length - 1) 0 + 1)
      ≤ B ^ (l.length - 1) * m.getD (m.length - 1) 0 := Nat.mul_le_mul_left _ h
  rw [hlen] at this hlow hvl
  nat_omega

theorem scale_spec {B lead : Nat} (hlead : lead < B) :
    0 < scale B lead ∧ scale B lead * (lead + 1) ≤ B := by
  unfold scale
  refine ⟨Nat.div_pos (by omega) (by omega), Nat.div_mul_le_self B (lead + 1)⟩

/-- The general case: quotient `X / Y`, remainder `X % Y`. -/
theorem divLong_spec {B : Nat} (hB : 2 ≤ B) {xd yd : List Nat}
    (hx : Normal B xd) (hy : Normal B yd) (hy2 : 2 ≤ yd.length)
    (hgt : val B yd < val B xd) :
    val B (divLong B xd yd).1 = val B xd / val B yd ∧
    val B (divLong B xd yd).2 = val B xd % val B yd ∧
    Digits B (divLong B xd yd).1 ∧ Normal B (divLong B xd yd).2 := by
  have hB0 : 0 < B := by omega
  have hyne : yd ≠ [] := by intro h; rw [h] at hy2; simp at hy2
  have hxne : xd ≠ [] := by intro h; rw [h] at hgt; simp at hgt
  -- lengths: x has at least as many digits as y
  have hlen : yd.length ≤ xd.length := by
    rcases Nat.lt_or_ge xd.length yd.length with h | h
    · exfalso
      have h1 := hy.pow_le hyne
      have h2 := val_lt_pow hx.1
      have h3 : B ^ xd.length ≤ B ^ (yd.length - 1) :=
        Nat.pow_le_pow_right hB0 (by omega)
      omega
    · exact h
  generalize hX : val B xd = X at *
  generalize hY : val B yd = Y at *
  have hYpow : B ^ (yd.length - 1) ≤ Y := by rw [← hY]; exact hy.pow_le hyne
  have hYlt : Y < B ^ yd.length := by rw [← hY]; exact val_lt_pow hy.1
  have hlead := getD_lt hB0 hy.1 (yd.length - 1)
  have hleadpos : 0 < yd.getD (yd.length - 1) 0 := by
    rcases hy.2 with h | h
    · exact absurd h hyne
    · exact h
  obtain ⟨hs0, hs1⟩ := scale_spec hlead
  unfold divLong
  generalize hsd : scale B (yd.getD (yd.length - 1) 0) = s at *
  -- the scaled operands: values s * X and s * Y, s * Y keeps its length
  have hYs : s * Y < B ^ yd.length := by
    -- Y < (lead + 1) * B ^ (n - 1)
    have hvy : Y = val B (yd.take (yd.length - 1))
        + B ^ (yd.length - 1) * yd.getD (yd.length - 1) 0 := by
      rw [← hY]
      conv => lhs; rw [split_top1 yd hyne]
      rw [val_append]; simp [List.length_take]
    have hlow := val_lt_pow (hy.1.take (yd.length - 1))
    simp only [List.length_take] at hlow
    rw [Nat.min_eq_left (by omega)] at hlow
    have h1 : Y < B ^ (yd.length - 1) * (yd.getD (yd.length - 1) 0 + 1) := by
      rw [Nat.mul_succ]; omega
    have h2 : s * Y < s * (B ^ (yd.length - 1) * (yd.getD (yd.length - 1) 0 + 1)) :=
      (Nat.mul_lt_mul_left hs0).2 h1
    have h3 : s * (B ^ (yd.length - 1) * (yd.getD (yd.length - 1) 0 + 1))
        ≤ B ^ (yd.length - 1) * B := by
      have := Nat.mul_le_mul_left (B ^ (yd.length - 1)) hs1
      nat_omega
    have h4 : B ^ (yd.length - 1) * B = B ^ yd.length := by
      rw [← Nat.pow_succ]; congr 1; omega
    omega
  have hab : ∃ a b : List Nat,
      (if s ≠ 1 then
        ((if (mulDigit B s xd).2 ≠ 0 then (mulDigit B s xd).1 ++ [(mulDigit B s xd).2]
          else (mulDigit B s xd).1), (mulDigit B s yd).1)
       else (xd, yd)) = (a, b) ∧
      val B a = s * X ∧ val B b = s * Y ∧ Digits B a ∧ Digits B b ∧
      b.length = yd.length ∧ xd.length ≤ a.length := by
    by_cases h1 : s = 1
    · refine ⟨xd, yd, by simp [h1], by rw [h1, Nat.one_mul, hX],
        by rw [h1, Nat.one_mul, hY], hx.1, hy.1, rfl, Nat.le_refl _⟩
    · have hmx := mulDigit_val B s xd
      have hmy := mulDigit_val B s yd
      rw [hX] at hmx
      rw [hY] at hmy
      have hcy : (mulDigit B s yd).2 = 0 := by
        rcases Nat.eq_zero_or_pos (mulDigit B s yd).2 with h | h
        · exact h
        · exfalso
          have : B ^ yd.length * 1 ≤ B ^ yd.length * (mulDigit B s yd).2 :=
            Nat.mul_le_mul_left _ h
          omega
      rw [hcy, Nat.mul_zero, Nat.add_zero] at hmy
      have hdx : Digits B (mulDigit B s xd).1 := mulDigitAux_digits hB0
      have hdy : Digits B (mulDigit B s yd).1 := mulDigitAux_digits hB0
      have hcx : (mulDigit B s xd).2 < B :=
        mulDigitAux_carry hB0 (by
          have := hs1
          have : s * 1 ≤ s * yd.getD (yd.length - 1) 0 := Nat.mul_le_mul_left s hleadpos
          nat_omega) hx.1
      have hlx : (mulDigit B s xd).1.length = xd.length := mulDigitAux_length _ _ _ _
      have hly : (mulDigit B s yd).1.length = yd.length := mulDigitAux_length _ _ _ _
      by_cases h2 : (mulDigit B s xd).2 = 0
      · refine ⟨(mulDigit B s xd).1, (mulDigit B s yd).1, by simp [h1, h2], ?_, hmy,
          hdx, hdy, hly, by simp [hlx]⟩
        rw [h2, Nat.mul_zero, Nat.add_zero] at hmx; exact hmx
      · refine ⟨(mulDigit B s xd).1 ++ [(mulDigit B s xd).2], (mulDigit B s yd).1,
          by simp [h1, h2], ?_, hmy, hdx.append (Digits.cons hcx (Digits.nil B)),
          hdy, hly, by simp [hlx]⟩
        rw [val_append, hlx]; simpa using hmx
  obtain ⟨a, b, habeq, hva, hvb, hda, hdb, hlb, hla⟩ := hab
  simp only [habeq]
  have hbne : b ≠ [] := by intro h; rw [h] at hlb; simp at hlb; omega
  -- b is a divisor in the sense of `step`
  have hbpow : B ^ (b.length - 1) ≤ val B b := by
    rw [hvb, hlb]
    have := Nat.mul_le_mul_right Y (show 1 ≤ s from hs0)
    omega
  have hbdiv : Divisor B b := ⟨by omega, hdb, top_pos hdb hbne hbpow⟩
  -- the dividend with the extra zero digit, if needed
  generalize ha' : (if b.getD (b.length - 1) 0 ≤ a.getD (a.length - 1) 0
    then a ++ [0] else a) = a'
  have hva' : val B a' = s * X := by
    rw [← ha']; split <;> simp [hva]
  have hda' : Digits B a' := by
    rw [← ha']; split
    · exact hda.append (Digits.cons hB0 (Digits.nil B))
    · exact hda
  have hla' : b.length ≤ a'.length := by
    rw [← ha']; split <;> (try simp only [List.length_append, List.length_singleton]) <;> omega
  have hane : a ≠ [] := by
    intro h; rw [h] at hla; simp at hla; exact hxne hla
  -- the top b.length digits of a' denote less than b
  have htop : val B (a'.drop (a'.length - b.length)) < val B b := by
    rw [← ha']
    split
    · rename_i hge
      -- the top digits are a's top b.length - 1 digits and a zero
      have hd : (a ++ [0]).drop ((a ++ [0]).length - b.length)
          = a.drop (a.length - (b.length - 1)) ++ [0] := by
        rw [List.drop_append_of_le_length (by simp; omega)]
        congr 1
        simp; omega
      rw [hd, val_append_zero]
      have := val_lt_pow (hda.drop (a.length - (b.length - 1)))
      simp only [List.length_drop] at this
      have h1 : a.length - (a.length - (b.length - 1)) = b.length - 1 := by omega
      rw [h1] at this
      omega
    · rename_i hlt
      have hlt' : a.getD (a.length - 1) 0 < b.getD (b.length - 1) 0 := by omega
      apply val_lt_of_top_lt (hda.drop _) (by simp; omega)
      · intro h
        have := congrArg List.length h
        simp at this; omega
      · have e : (a.drop (a.length - b.length)).length - 1 + (a.length - b.length)
            = a.length - 1 := by simp; omega
        have : (a.drop (a.length - b.length)).getD
            ((a.drop (a.length - b.length)).length - 1) 0 = a.getD (a.length - 1) 0 := by
          simp only [List.getD, List.getElem?_drop]
          rw [Nat.add_comm, e]
        rw [this]; exact hlt'
  -- long division
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := longDiv_spec hB0 hbdiv
    (a'.take (a'.length - b.length)) (a'.drop (a'.length - b.length))
    (hda'.take _) (hda'.drop _) (by simp; omega) htop
  rw [List.take_append_drop, hva', hvb] at l1
  rw [hvb] at l2
  generalize hr : longDiv B b (a'.take (a'.length - b.length))
    (a'.drop (a'.length - b.length)) = r at l1 l2 l3 l4 l5 l6
  have hYpos : 0 < Y := by have : 0 < B ^ (yd.length - 1) := Nat.pow_pos hB0; omega
  -- s * X = Q * (s * Y) + R with R < s * Y: Q = X / Y and R = s * (X % Y)
  have hqr : val B r.1 = X / Y ∧ val B r.2 = s * (X % Y) := by
    have hu := (Nat.div_mod_unique (b := s * Y) (a := s * X) (d := val B r.1)
      (c := val B r.2) (Nat.mul_pos hs0 hYpos)).mpr ⟨by nat_omega, l2⟩
    rw [Nat.mul_div_mul_left _ _ hs0, Nat.mul_mod_mul_left] at hu
    exact ⟨hu.1.symm, hu.2.symm⟩
  refine ⟨hqr.1, ?_, l5, ?_⟩
  rotate_left
  · -- at most one most significant zero digit is left after unscaling
    split
    · have : s * 1 ≤ s * (yd.getD (yd.length - 1) 0 + 1) :=
        Nat.mul_le_mul_left s (by omega)
      exact normal_dropLastZero_divDigit hs0 (by omega) (strip_normal l4)
    · rw [dropLastZero_of_normal (strip_normal l4)]
      exact strip_normal l4
  rw [val_dropLastZero]
  split
  · -- unscale: divide the remainder by s
    have hd := divDigit_spec (B := B) hs0 (strip r.2)
    rw [val_strip, hqr.2] at hd
    obtain ⟨d1, d2⟩ := hd
    have hu := (Nat.div_mod_unique (b := s) (a := s * (X % Y))
      (d := val B (divDigit B s (strip r.2)).1) (c := (divDigit B s (strip r.2)).2)
      hs0).mpr ⟨by omega, d2⟩
    rw [Nat.mul_div_cancel_left _ hs0] at hu
    exact hu.1.symm
  · rename_i h
    have : s = 1 := by omega
    rw [val_strip, hqr.2, this, Nat.one_mul]

/-- In every case of `BigInt::div` in which the dividend's magnitude
exceeds the divisor's, the digit strings denote `X / Y` and `X % Y`. -/
theorem div_gt_spec {B small : Nat} (hB : 2 ≤ B) {x y : BigInt}
    (hx : Normal B x.digits) (hy : Normal B y.digits) (hy0 : y.digits ≠ [])
    (hgt : y.mag B < x.mag B) :
    let qr : List Nat × List Nat :=
      if x.digits.length ≤ small then
        (ofNat B (val B x.digits / val B y.digits),
         ofNat B (val B x.digits % val B y.digits))
      else if y.digits.length = 1 then
        let r := divDigit B (y.digits.getD 0 0) x.digits
        (r.1, if r.2 = 0 then [] else [r.2])
      else divLong B x.digits y.digits
    val B qr.1 = x.mag B / y.mag B ∧ val B qr.2 = x.mag B % y.mag B := by
  intro qr
  unfold BigInt.mag at *
  simp only [qr]
  split
  · exact ⟨(ofNat_spec hB _).1, (ofNat_spec hB _).1⟩
  · split
    · rename_i _ h1
      -- a single-digit divisor
      have hd : 0 < y.digits.getD 0 0 := by
        rcases hy.2 with h | h
        · exact absurd h hy0
        · rw [h1] at h; exact h
      have hyv : val B y.digits = y.digits.getD 0 0 := by
        match hyd : y.digits, h1 with
        | [d], _ => simp [List.getD]
      obtain ⟨d1, d2⟩ := divDigit_spec (B := B) hd x.digits
      have hu := (Nat.div_mod_unique (b := y.digits.getD 0 0) (a := val B x.digits)
        (d := val B (divDigit B (y.digits.getD 0 0) x.digits).1)
        (c := (divDigit B (y.digits.getD 0 0) x.digits).2) hd).mpr ⟨by omega, d2⟩
      rw [hyv]
      refine ⟨hu.1.symm, ?_⟩
      split
      · rename_i h0
        rw [val_nil, hu.2, h0]
      · simp only [val_cons, val_nil, Nat.mul_zero, Nat.add_zero]
        rw [hu.2]
    · rename_i _ h1
      have h2 : 2 ≤ y.digits.length := by
        have : y.digits.length ≠ 0 := fun h => hy0 (List.eq_nil_of_length_eq_zero h)
        omega
      have := divLong_spec hB hx hy h2 hgt
      exact ⟨this.1, this.2.1⟩

/-- In the same cases, the quotient's digits are digits and the remainder
has no most significant zero digit. -/
theorem div_gt_normal {B small : Nat} (hB : 2 ≤ B) {x y : BigInt}
    (hx : Normal B x.digits) (hy : Normal B y.digits) (hy0 : y.digits ≠ [])
    (hgt : y.mag B < x.mag B) :
    let qr : List Nat × List Nat :=
      if x.digits.length ≤ small then
        (ofNat B (val B x.digits / val B y.digits),
         ofNat B (val B x.digits % val B y.digits))
      else if y.digits.length = 1 then
        let r := divDigit B (y.digits.getD 0 0) x.digits
        (r.1, if r.2 = 0 then [] else [r.2])
      else divLong B x.digits y.digits
    Digits B qr.1 ∧ Normal B qr.2 := by
  intro qr
  unfold BigInt.mag at *
  simp only [qr]
  split
  · exact ⟨(ofNat_spec hB _).2, ofNat_normal hB _⟩
  · split
    · rename_i _ h1
      have hd : 0 < y.digits.getD 0 0 := by
        rcases hy.2 with h | h
        · exact absurd h hy0
        · rw [h1] at h; exact h
      have hdB : y.digits.getD 0 0 < B := getD_lt (by omega) hy.1 0
      refine ⟨divDigit_digits hd hx.1, ?_⟩
      split
      · exact Normal.nil B
      · rename_i h0
        exact Normal.single (by omega)
          (Nat.lt_trans (divDigit_spec (B := B) hd x.digits).2 hdB)
    · rename_i _ h1
      have h2 : 2 ≤ y.digits.length := by
        have : y.digits.length ≠ 0 := fun h => hy0 (List.eq_nil_of_length_eq_zero h)
        omega
      have := divLong_spec hB hx hy h2 hgt
      exact ⟨this.2.2.1, this.2.2.2⟩

/-! ## The theorem -/

/-- A sign and a magnitude as an integer. -/
def signed (p : Bool) (n : Nat) : Int := if p then (n : Int) else -(n : Int)

theorem toInt_eq (B : Nat) (x : BigInt) : x.toInt B = signed x.positive (x.mag B) := rfl

theorem signed_zero (p : Bool) : signed p 0 = 0 := by cases p <;> simp [signed]

theorem natAbs_signed (p : Bool) (n : Nat) : (signed p n).natAbs = n := by
  cases p <;> simp [signed]

/-- The quotient and the remainder of `div`, as signs and magnitudes. -/
theorem div_signed {B small : Nat} (hB : 2 ≤ B) {x y : BigInt}
    (hx : Normal B x.digits) (hy : Normal B y.digits) (hy0 : y.digits ≠ []) :
    let qr := div B small x y
    qr.1.toInt B = signed (x.positive == y.positive) (x.mag B / y.mag B) ∧
    qr.2.toInt B = signed x.positive (x.mag B % y.mag B) := by
  intro qr
  have hB0 : 0 < B := by omega
  have hc := ucompare_eq hB0 hx hy
  simp only [qr, div]
  split
  · rename_i h
    rw [hc] at h
    have hlt := Nat.compare_eq_lt.mp h
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, signed_zero]
    exact ⟨by simp [BigInt.toInt, BigInt.mag], rfl⟩
  · rename_i h
    rw [hc] at h
    have heq := Nat.compare_eq_eq.mp h
    have hYpos : 0 < y.mag B := by
      have := hy.pow_le hy0
      have : 0 < B ^ (y.digits.length - 1) := Nat.pow_pos hB0
      unfold BigInt.mag; omega
    rw [heq, Nat.div_self hYpos, Nat.mod_self, signed_zero]
    exact ⟨by simp [BigInt.toInt, BigInt.mag, signed],
      by simp [BigInt.toInt, BigInt.mag]⟩
  · rename_i h
    rw [hc] at h
    have hgt := Nat.compare_eq_gt.mp h
    obtain ⟨h1, h2⟩ := div_gt_spec (small := small) hB hx hy hy0 hgt
    generalize (if x.digits.length ≤ small then
        (ofNat B (val B x.digits / val B y.digits),
         ofNat B (val B x.digits % val B y.digits))
      else if y.digits.length = 1 then
        let r := divDigit B (y.digits.getD 0 0) x.digits
        (r.1, if r.2 = 0 then [] else [r.2])
      else divLong B x.digits y.digits) = qr at h1 h2
    simp only [BigInt.mag] at h1 h2 ⊢
    constructor
    · show signed ((strip qr.1).length == 0 || x.positive == y.positive)
        (val B (strip qr.1)) = _
      rw [val_strip, h1]
      cases hq : (strip qr.1).length == 0
      · simp only [Bool.false_or]
      · have h0 : strip qr.1 = [] := List.eq_nil_of_length_eq_zero (by simpa using hq)
        have h1' := h1
        rw [← val_strip, h0, val_nil] at h1'
        rw [← h1', signed_zero, signed_zero]
    · show signed (qr.2.length == 0 || x.positive) (val B qr.2) = _
      rw [h2]
      cases hr : qr.2.length == 0
      · simp only [Bool.false_or]
      · have h0 : qr.2 = [] := List.eq_nil_of_length_eq_zero (by simpa using hr)
        have h2' := h2
        rw [h0, val_nil] at h2'
        rw [← h2', signed_zero, signed_zero]

/-- `BigInt::div (x, y)` for normal `x` and `y` with `y ≠ 0`: `x = q * y + r`,
`|r| < |y|`, and `r` is zero or has the sign of `x`. -/
theorem div_spec {B small : Nat} (hB : 2 ≤ B) {x y : BigInt}
    (hx : Normal B x.digits) (hy : Normal B y.digits) (hy0 : y.digits ≠ []) :
    let qr := div B small x y
    x.toInt B = qr.1.toInt B * y.toInt B + qr.2.toInt B ∧
    (qr.2.toInt B).natAbs < (y.toInt B).natAbs ∧
    (qr.2.toInt B = 0 ∨ (qr.2.toInt B < 0 ↔ x.toInt B < 0)) := by
  intro qr
  have hB0 : 0 < B := by omega
  obtain ⟨hq, hr⟩ := div_signed (small := small) hB hx hy hy0
  have hYpos : 0 < y.mag B := by
    have := hy.pow_le hy0
    have : 0 < B ^ (y.digits.length - 1) := Nat.pow_pos hB0
    unfold BigInt.mag; omega
  simp only [qr]
  rw [hq, hr, toInt_eq B x, toInt_eq B y]
  generalize x.mag B = X at *
  generalize y.mag B = Y at *
  have hdm : X = X / Y * Y + X % Y := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod X Y).symm
  have hlt : X % Y < Y := Nat.mod_lt X hYpos
  have hle : X % Y ≤ X := Nat.mod_le X Y
  generalize X / Y = Q at *
  generalize X % Y = R at *
  refine ⟨?_, ?_, ?_⟩
  · have hc : (X : Int) = (Q : Int) * (Y : Int) + (R : Int) := by
      rw [hdm]; push_cast; rfl
    cases x.positive <;> cases y.positive <;>
      simp [signed, hc, Int.neg_mul, Int.mul_neg] <;> omega
  · rw [natAbs_signed, natAbs_signed]; exact hlt
  · rcases Nat.eq_zero_or_pos R with h0 | h0
    · left; rw [h0, signed_zero]
    · right
      cases x.positive <;> simp [signed] <;> omega

/-! ## The representation of the results -/

/-- The invariant of a `BigInt`: its digits are normal, and zero is
positive. -/
def Canonical (B : Nat) (x : BigInt) : Prop :=
  Normal B x.digits ∧ (x.digits = [] → x.positive = true)

/-- `BigInt::div` maintains the invariant: the quotient and the remainder
have no most significant zero digit, and zero is positive. -/
theorem div_canonical {B small : Nat} (hB : 2 ≤ B) {x y : BigInt}
    (hx : Canonical B x) (hy : Canonical B y) (hy0 : y.digits ≠ []) :
    Canonical B (div B small x y).1 ∧ Canonical B (div B small x y).2 := by
  have hc := ucompare_eq (by omega : 0 < B) hx.1 hy.1
  unfold div
  split
  · exact ⟨⟨Normal.nil B, fun _ => rfl⟩, hx⟩
  · exact ⟨⟨Normal.single (by omega) (by omega), fun h => by cases h⟩,
      ⟨Normal.nil B, fun _ => rfl⟩⟩
  · rename_i h
    rw [hc] at h
    have hgt := Nat.compare_eq_gt.mp h
    obtain ⟨h1, h2⟩ := div_gt_normal (small := small) hB hx.1 hy.1 hy0 hgt
    generalize (if x.digits.length ≤ small then
        (ofNat B (val B x.digits / val B y.digits),
         ofNat B (val B x.digits % val B y.digits))
      else if y.digits.length = 1 then
        let r := divDigit B (y.digits.getD 0 0) x.digits
        (r.1, if r.2 = 0 then [] else [r.2])
      else divLong B x.digits y.digits) = qr at h1 h2 ⊢
    refine ⟨⟨strip_normal h1, fun h0 => ?_⟩, ⟨h2, fun h0 => ?_⟩⟩
    · simp only at h0 ⊢
      simp [h0]
    · simp only at h0 ⊢
      simp [h0]

end BigIntDiv
