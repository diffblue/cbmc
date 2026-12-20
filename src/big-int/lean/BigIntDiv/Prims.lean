import BigIntDiv.Digits

/-!
# Digit-string primitives of `bigint.cc`

Each definition follows one C function's loop, digit by digit, with the same
carries.  `twodig_t` arithmetic is modelled by `Nat`; the bounds proved for
the carries show that every intermediate value stays below `B * B`, so it
fits in `twodig_t`.  `onedig_t (x)` is `x % B` and `x >> single_bits` is
`x / B`.
-/

namespace BigIntDiv

/-- A carry out of `c + d * x` with digits `c`, `d`, `x` is again a digit. -/
theorem carry_lt {B c d x : Nat} (hc : c < B) (hd : d < B) (hx : x < B) :
    (c + d * x) / B < B := by
  have h1 : d * x ≤ (B - 1) * (B - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (B - 1) * B = (B - 1) * (B - 1) + (B - 1) := by
    cases B with
    | zero => omega
    | succ b => simp [Nat.mul_succ]
  have h3 : (B - 1) * B < B * B := (Nat.mul_lt_mul_right (by omega)).2 (by omega)
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  omega

/-! ## `digit_mul (b, l, d)`: multiply by a single digit -/

/-- The loop of `digit_mul (onedig_t *b, unsigned l, onedig_t d)` with carry
`p`; returns the new digits and the overflowing digit. -/
def mulDigitAux (B d : Nat) : Nat → List Nat → List Nat × Nat
  | p, [] => ([], p)
  | p, x :: xs =>
    let p' := p + d * x
    let r := mulDigitAux B d (p' / B) xs
    (p' % B :: r.1, r.2)

/-- `digit_mul (b, l, d)`: the product's low `l` digits and the overflowing
digit (the return value). -/
def mulDigit (B d : Nat) (l : List Nat) : List Nat × Nat := mulDigitAux B d 0 l

theorem mulDigitAux_length (B d p : Nat) (l : List Nat) :
    (mulDigitAux B d p l).1.length = l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons x xs ih => simp [mulDigitAux, ih]

theorem mulDigitAux_val (B d p : Nat) (l : List Nat) :
    val B (mulDigitAux B d p l).1 + B ^ l.length * (mulDigitAux B d p l).2
      = p + d * val B l := by
  induction l generalizing p with
  | nil => simp [mulDigitAux]
  | cons x xs ih =>
    simp only [mulDigitAux, val_cons, List.length_cons, Nat.pow_succ]
    have hih := ih ((p + d * x) / B)
    have hmd := Nat.mod_add_div (p + d * x) B
    -- B * (v + B ^ n * c) = B * (p' / B + d * w)
    have hB : B * (val B (mulDigitAux B d ((p + d * x) / B) xs).1
        + B ^ xs.length * (mulDigitAux B d ((p + d * x) / B) xs).2)
        = B * ((p + d * x) / B + d * val B xs) := by rw [hih]
    generalize (p + d * x) / B = c at hB hmd
    generalize (p + d * x) % B = m at hmd
    nat_omega

theorem mulDigitAux_digits {B d p : Nat} {l : List Nat} (hB : 0 < B) :
    Digits B (mulDigitAux B d p l).1 := by
  induction l generalizing p with
  | nil => exact Digits.nil B
  | cons x xs ih => exact Digits.cons (Nat.mod_lt _ hB) ih

theorem mulDigitAux_carry {B d p : Nat} {l : List Nat} (hp : p < B)
    (hd : d < B) (hl : Digits B l) : (mulDigitAux B d p l).2 < B := by
  induction l generalizing p with
  | nil => exact hp
  | cons x xs ih => exact ih (carry_lt hp hd hl.head) hl.tail

theorem mulDigit_val (B d : Nat) (l : List Nat) :
    val B (mulDigit B d l).1 + B ^ l.length * (mulDigit B d l).2
      = d * val B l := by
  simpa using mulDigitAux_val B d 0 l

/-! ## `digit_div (b, l, d)`: divide by a single digit -/

/-- `digit_div (onedig_t *b, unsigned l, onedig_t d)`: from the most
significant digit down, `r = r * B + b[i]; b[i] = r / d; r %= d`.  (The C
code forms `r * B + b[i]` as `r << single_bits | b[i]`, which is the same
since `b[i] < B`.)  Returns the quotient digits and the remainder. -/
def divDigit (B d : Nat) : List Nat → List Nat × Nat
  | [] => ([], 0)
  | x :: xs =>
    let r := divDigit B d xs
    let w := r.2 * B + x
    (w / d :: r.1, w % d)

theorem divDigit_length (B d : Nat) (l : List Nat) :
    (divDigit B d l).1.length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [divDigit, ih]

theorem divDigit_spec {B d : Nat} (hd : 0 < d) (l : List Nat) :
    d * val B (divDigit B d l).1 + (divDigit B d l).2 = val B l
      ∧ (divDigit B d l).2 < d := by
  induction l with
  | nil => simp [divDigit, hd]
  | cons x xs ih =>
    obtain ⟨ih1, _⟩ := ih
    refine ⟨?_, Nat.mod_lt _ hd⟩
    simp only [divDigit, val_cons]
    have hdm := Nat.div_add_mod ((divDigit B d xs).2 * B + x) d
    have hB : B * (d * val B (divDigit B d xs).1 + (divDigit B d xs).2)
        = B * val B xs := by rw [ih1]
    generalize ((divDigit B d xs).2 * B + x) / d = a at hdm ⊢
    generalize ((divDigit B d xs).2 * B + x) % d = b at hdm ⊢
    nat_omega

theorem divDigit_digits {B d : Nat} (hd : 0 < d) {l : List Nat}
    (hl : Digits B l) : Digits B (divDigit B d l).1 := by
  induction l with
  | nil => exact Digits.nil B
  | cons x xs ih =>
    apply Digits.cons _ (ih hl.tail)
    have hr := (divDigit_spec (B := B) hd xs).2
    have hx := hl.head
    -- r * B + x < (r + 1) * B ≤ d * B
    have h1 : ((divDigit B d xs).2 + 1) * B ≤ d * B := Nat.mul_le_mul_right B hr
    rw [Nat.succ_mul] at h1
    rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm B d]
    omega

/-! ## `multiply_and_subtract (r, y, l, q)` -/

/-- The loop of `multiply_and_subtract (onedig_t *r, onedig_t const *y,
unsigned l, onedig_t q)`, with its carries `p` (of `q * y`) and `h` (one
minus the borrow): `r` has `l + 1` digits and `y` has `l`.  Returns the new
digits of `r` and `h >> single_bits`. -/
def mulSubAux (B q : Nat) : Nat → Nat → List Nat → List Nat → List Nat × Nat
  | p, h, [rl], [] =>
    let h' := h + rl + (B - 1) - p
    ([h' % B], h' / B)
  | p, h, ri :: rs, yi :: ys =>
    let p' := p + q * yi
    let h' := h + ri + (B - 1) - p' % B
    let r := mulSubAux B q (p' / B) (h' / B) rs ys
    (h' % B :: r.1, r.2)
  | _, _, rs, _ => (rs, 0)

/-- `multiply_and_subtract (r, y, l, q)`: `p = 0` and `h = 1` initially. -/
def mulSub (B q : Nat) (r y : List Nat) : List Nat × Nat := mulSubAux B q 0 1 r y

theorem mulSubAux_spec {B q : Nat} (hB : 0 < B) (hq : q < B) :
    ∀ (y r : List Nat) (p h : Nat), r.length = y.length + 1 → Digits B r →
      Digits B y → p < B → h ≤ 1 →
      val B (mulSubAux B q p h r y).1 + B ^ r.length * (mulSubAux B q p h r y).2
          + p + q * val B y + 1 = h + val B r + B ^ r.length
        ∧ (mulSubAux B q p h r y).2 ≤ 1
        ∧ (mulSubAux B q p h r y).1.length = r.length
        ∧ Digits B (mulSubAux B q p h r y).1 := by
  intro y
  induction y with
  | nil =>
    intro r p h hlen hr _ hp hh
    match r, hlen with
    | [rl], _ =>
      have hrl := hr.head
      simp only [mulSubAux, val_cons, val_nil, Nat.mul_zero, Nat.add_zero,
        List.length_cons, List.length_nil, Nat.pow_one, Nat.zero_add]
      have hmd := Nat.mod_add_div (h + rl + (B - 1) - p) B
      refine ⟨by omega, ?_, by simp, Digits.cons (Nat.mod_lt _ hB) (Digits.nil B)⟩
      rw [Nat.div_le_iff_le_mul_add_pred hB]
      omega
  | cons yi ys ih =>
    intro r p h hlen hr hy hp hh
    match r, hlen with
    | ri :: rs, hlen =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hri := hr.head
      have hyi := hy.head
      have hp' : (p + q * yi) / B < B := carry_lt hp hq hyi
      have hm := Nat.mod_lt (p + q * yi) hB
      have hh' : (h + ri + (B - 1) - (p + q * yi) % B) / B ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hB]
        omega
      obtain ⟨iv, ic, il, id⟩ := ih rs _ _ hlen hr.tail hy.tail hp' hh'
      simp only [mulSubAux, val_cons, List.length_cons]
      refine ⟨?_, ic, by rw [il], Digits.cons (Nat.mod_lt _ hB) id⟩
      have hmd1 := Nat.mod_add_div (h + ri + (B - 1) - (p + q * yi) % B) B
      have hmd2 := Nat.mod_add_div (p + q * yi) B
      have hB' := congrArg (B * ·) iv
      simp only [Nat.mul_add, Nat.mul_one] at hB'
      rw [Nat.pow_succ, Nat.mul_comm (B ^ rs.length) B, Nat.mul_assoc]
      rw [Nat.mul_left_comm B q] at hB'
      rw [Nat.mul_add q yi]
      omega

/-- `multiply_and_subtract` subtracts `q * y` from `r` modulo
`B ^ (l + 1)`; it returns 1 if there was no borrow and 0 if there was. -/
theorem mulSub_spec {B q : Nat} (hB : 0 < B) (hq : q < B) {r y : List Nat}
    (hlen : r.length = y.length + 1) (hr : Digits B r) (hy : Digits B y) :
    let m := mulSub B q r y
    m.1.length = r.length ∧ Digits B m.1 ∧
    (q * val B y ≤ val B r → m.2 = 1 ∧ val B m.1 + q * val B y = val B r) ∧
    (val B r < q * val B y →
      m.2 = 0 ∧ val B m.1 + q * val B y = val B r + B ^ r.length) := by
  obtain ⟨hv, hc, hl, hd⟩ :=
    mulSubAux_spec hB hq y r 0 1 hlen hr hy hB (Nat.le_refl 1)
  have hlt := val_lt_pow hd
  rw [hl] at hlt
  refine ⟨hl, hd, ?_, ?_⟩
  · intro hle
    have : (mulSubAux B q 0 1 r y).2 = 1 := by
      rcases Nat.lt_or_ge (mulSubAux B q 0 1 r y).2 1 with h0 | h1
      · have : (mulSubAux B q 0 1 r y).2 = 0 := by omega
        rw [this, Nat.mul_zero] at hv
        omega
      · omega
    refine ⟨this, ?_⟩
    rw [this, Nat.mul_one] at hv
    unfold mulSub
    omega
  · intro hlt'
    have : (mulSubAux B q 0 1 r y).2 = 0 := by
      rcases Nat.lt_or_ge (mulSubAux B q 0 1 r y).2 1 with h0 | h1
      · omega
      · have : (mulSubAux B q 0 1 r y).2 = 1 := by omega
        rw [this, Nat.mul_one] at hv
        omega
    refine ⟨this, ?_⟩
    rw [this, Nat.mul_zero] at hv
    unfold mulSub
    omega

/-! ## `add_back (r, y, l)` -/

/-- The loop of `add_back (onedig_t *r, onedig_t const *y, unsigned l)` over
the low `l` digits of `r`, with carry `h`; the carry out is dropped. -/
def addBackAux (B : Nat) : Nat → List Nat → List Nat → List Nat × Nat
  | h, ri :: rs, yi :: ys =>
    let h' := h + ri + yi
    let r := addBackAux B (h' / B) rs ys
    (h' % B :: r.1, r.2)
  | h, _, _ => ([], h)

/-- `add_back (r, y, l)`: adds `y` to the low `l` digits of `r` and sets
`r[l]` to zero. -/
def addBack (B : Nat) (r y : List Nat) : List Nat :=
  (addBackAux B 0 (r.take y.length) y).1 ++ [0]

theorem addBackAux_spec {B : Nat} (hB : 0 < B) :
    ∀ (y r : List Nat) (h : Nat), r.length = y.length →
      val B (addBackAux B h r y).1 + B ^ y.length * (addBackAux B h r y).2
          = h + val B r + val B y
        ∧ (addBackAux B h r y).1.length = y.length
        ∧ Digits B (addBackAux B h r y).1 := by
  intro y
  induction y with
  | nil =>
    intro r h hlen
    match r, hlen with
    | [], _ => simp [addBackAux, Digits.nil]
  | cons yi ys ih =>
    intro r h hlen
    match r, hlen with
    | ri :: rs, hlen =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨iv, il, id⟩ := ih rs ((h + ri + yi) / B) hlen
      simp only [addBackAux, val_cons, List.length_cons]
      refine ⟨?_, by rw [il], Digits.cons (Nat.mod_lt _ hB) id⟩
      have hmd := Nat.mod_add_div (h + ri + yi) B
      have hB' := congrArg (B * ·) iv
      simp only [Nat.mul_add] at hB'
      rw [Nat.pow_succ, Nat.mul_comm (B ^ ys.length) B, Nat.mul_assoc]
      omega

end BigIntDiv
