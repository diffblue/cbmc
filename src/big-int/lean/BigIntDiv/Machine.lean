import BigIntDiv.Assign

/-!
# Machine integers

`BigInt` converts between its digit strings and `ullong_t` and `llong_t` in
`digit_set`, `to_ulong`, `to_long`, `assign (llong_t)` and the operators that
take an `llong_t` or `ullong_t` operand, and it divides in `ullong_t` when
the dividend has at most `small` digits.  This file models these in the
machine arithmetic of C++, for the types that `bigint.hh` selects with GCC,
Clang and Visual Studio: `onedig_t` is a 32-bit `unsigned`, and `ullong_t`
and `llong_t` have 64 bits, so that `small` is 2 and the base is `2 ^ 32`.

Unsigned arithmetic is modulo `2 ^ 64`.  A signed negation `-l` is undefined
if the result is not a value of `llong_t` ([expr.pre]/4); `negLL` takes a
proof that it is, so that a model of code that negates a signed value has
to show that the negation is defined.  The code modelled here is that of
#2452, which negates in `ullong_t` instead.  Before #2452, `assign
(llong_t)`, `to_long`, `compare (llong_t)` and the five operators with an
`llong_t` operand negated in `llong_t`, which is undefined for `LLONG_MIN`
(`negLL_min_undefined`, `ofLLBefore2452_undefined`).
-/

namespace BigIntDiv

namespace Machine

/-- `single_bits`: the bits of `onedig_t`. -/
abbrev bits : Nat := 32

/-- The base of the digits. -/
abbrev base : Nat := 2 ^ bits

/-- `small = sizeof (ullong_t) / sizeof (onedig_t)`. -/
abbrev small : Nat := 2

/-- The values of `llong_t`. -/
def InLL (l : Int) : Prop := -2 ^ 63 ≤ l ∧ l < 2 ^ 63

/-- `-l` for `l` of type `llong_t`, which is defined only if `-l` is a value
of `llong_t`. -/
def negLL (l : Int) (_ : InLL (-l)) : Int := -l

/-- The negation of `LLONG_MIN` is undefined. -/
theorem negLL_min_undefined : ¬ InLL (-(-2 ^ 63)) := by
  unfold InLL; omega

/-- `static_cast<ullong_t> (l)`: `l` modulo `2 ^ 64` ([conv.integral]/2). -/
def ullOfLL (l : Int) : Nat := (l % 2 ^ 64).toNat

/-- `-u` for `u` of type `ullong_t`: `2 ^ 64 - u` modulo `2 ^ 64`
([expr.unary.op]/8). -/
def ullNeg (u : Nat) : Nat := (2 ^ 64 - u) % 2 ^ 64

/-- `static_cast<llong_t> (u)` for `u` of type `ullong_t`: the value of
`llong_t` congruent to `u` modulo `2 ^ 64` (C++20 [conv.integral]/3; before
C++20 implementation-defined, and GCC, Clang and Visual Studio define it the
same way). -/
def llOfULL (u : Nat) : Int := if u < 2 ^ 63 then (u : Int) else (u : Int) - 2 ^ 64

/-- `digit_set (ul, d, l)`: `d[l++] = onedig_t (ul); ul >>= single_bits;`,
then, as `small` is 2, `if (ul) d[l++] = onedig_t (ul);` (the loop for
`small > 2` is dead code).  `onedig_t (ul)` keeps the low `single_bits`
bits. -/
def digitSet (ul : Nat) : List Nat :=
  if ul = 0 then [] else
    let d0 := ul % base
    let ul := ul >>> bits
    if ul ≠ 0 then [d0, ul % base] else [d0]

/-- `to_ulong ()`: `for (i = length; i > 0; --i) { ul <<= single_bits; ul |=
digit[i - 1]; }`, in `ullong_t`. -/
def toULong (l : List Nat) : Nat :=
  l.foldr (fun d ul => (ul <<< bits) % 2 ^ 64 ||| d) 0

/-- `assign (llong_t l)`, and so `BigInt (llong_t)`, and `digit_set_signed (y,
d, len, positive)`, which the operators with an `llong_t` operand use:
`positive = l >= 0; digit_set (positive ? static_cast<ullong_t> (l) :
-static_cast<ullong_t> (l), ...)`. -/
def ofLL (l : Int) : BigInt :=
  let positive := decide (0 ≤ l)
  ⟨digitSet (if positive then ullOfLL l else ullNeg (ullOfLL l)), positive⟩

/-- `assign (ullong_t ul)`, `BigInt (ullong_t)`, and the operand of the
operators with an `ullong_t` operand: `digit_set (ul, ...)`, positive. -/
def ofULL (u : Nat) : BigInt := ⟨digitSet u, true⟩

/-- `assign (llong_t l)` before #2452: `digit_set (ullong_t (-l), ...)` for a
negative `l`, a signed negation, which needs a proof that it is defined. -/
def ofLLBefore2452 (l : Int) (h : 0 ≤ l ∨ InLL (-l)) : BigInt :=
  if h0 : 0 ≤ l then ⟨digitSet (ullOfLL l), true⟩
  else ⟨digitSet (ullOfLL (negLL l (h.resolve_left h0))), false⟩

/-- The model of `assign (llong_t l)` before #2452 is not defined for every
`l` of `llong_t`: it negates `LLONG_MIN`.  The same holds for `to_long`,
`compare (llong_t)` and the operators with an `llong_t` operand before
#2452. -/
theorem ofLLBefore2452_undefined : ¬ ∀ l, InLL l → 0 ≤ l ∨ InLL (-l) := by
  intro h
  have := h (-2 ^ 63) (by unfold InLL; omega)
  unfold InLL at this
  omega

/-- `to_long ()`: `ul = to_ulong (); return positive ?
static_cast<llong_t> (ul) : static_cast<llong_t> (-ul);`. -/
def toLL (x : BigInt) : Int :=
  let ul := toULong x.digits
  if x.positive then llOfULL ul else llOfULL (ullNeg ul)

/-- `compare (ullong_t b)`: `-1` for a negative number, else the lengths,
then `digit_cmp`. -/
def compareULL (x : BigInt) (b : Nat) : Ordering :=
  if !x.positive then .lt else
    let dig := digitSet b
    if x.digits.length < dig.length then .lt
    else if x.digits.length > dig.length then .gt
    else digitCmp x.digits dig

/-- `compare (llong_t b)`: `compare (ullong_t (b))` for `b >= 0`, `1` for a
positive number, else the comparison of the magnitudes with
`-static_cast<ullong_t> (b)`, reversed. -/
def compareLL (x : BigInt) (b : Int) : Ordering :=
  if 0 ≤ b then compareULL x (ullOfLL b)
  else if x.positive then .gt
  else
    let dig := digitSet (ullNeg (ullOfLL b))
    if x.digits.length < dig.length then .gt
    else if x.digits.length > dig.length then .lt
    else (digitCmp x.digits dig).swap

/-! ## Conversions -/

theorem ofNat_zero (B : Nat) : ofNat B 0 = [] := by
  unfold ofNat; simp

theorem ofNat_cons {B n : Nat} (hB : 2 ≤ B) (hn : n ≠ 0) :
    ofNat B n = n % B :: ofNat B (n / B) := by
  conv => lhs; unfold ofNat
  rw [dif_neg (by omega)]

theorem digitSet_eq_ofNat {ul : Nat} (h : ul < 2 ^ 64) :
    digitSet ul = ofNat base ul := by
  unfold digitSet
  rw [Nat.shiftRight_eq_div_pow]
  by_cases h0 : ul = 0
  · rw [if_pos h0, h0, ofNat_zero]
  · rw [if_neg h0, ofNat_cons (by decide) h0]
    have hlt : ul / base < base := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa using h
    by_cases h1 : ul / base = 0
    · rw [if_neg (fun h => h h1), h1, ofNat_zero]
    · rw [if_pos h1, ofNat_cons (by decide) h1, Nat.div_eq_of_lt hlt, ofNat_zero]

/-- A normal digit string whose value is below `B ^ n` has at most `n`
digits. -/
theorem _root_.BigIntDiv.Normal.length_le {B n : Nat} (hB : 2 ≤ B) {l : List Nat}
    (h : Normal B l) (hv : val B l < B ^ n) : l.length ≤ n := by
  by_cases hne : l = []
  · rw [hne]; simp
  · have h1 := h.pow_le hne
    have h2 : B ^ (l.length - 1) < B ^ n := Nat.lt_of_le_of_lt h1 hv
    have := (Nat.pow_lt_pow_iff_right (by omega)).1 h2
    omega

theorem digitSet_spec {ul : Nat} (h : ul < 2 ^ 64) :
    Normal base (digitSet ul) ∧ val base (digitSet ul) = ul ∧
      (digitSet ul).length ≤ small := by
  rw [digitSet_eq_ofNat h]
  have hn := ofNat_normal (B := base) (by decide) ul
  have hv := (ofNat_spec (B := base) (by decide) ul).1
  refine ⟨hn, hv, hn.length_le (by decide) ?_⟩
  rw [hv]; simpa using h

/-- `to_ulong ()` of at most `small` digits does not overflow. -/
theorem toULong_eq {l : List Nat} (hl : Digits base l) (hlen : l.length ≤ small) :
    toULong l = val base l := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.length_cons, small] at hlen
    have ih' := ih hl.tail (by simp only [small]; omega)
    have hd := hl.head
    have hv := val_lt_pow hl.tail
    have hpow : base ^ ds.length ≤ base := by
      have : ds.length ≤ 1 := by omega
      calc base ^ ds.length ≤ base ^ 1 := Nat.pow_le_pow_right (by decide) this
        _ = base := Nat.pow_one _
    show (toULong ds <<< bits) % 2 ^ 64 ||| d = d + base * val base ds
    rw [ih', Nat.mod_eq_of_lt, ← Nat.shiftLeft_add_eq_or_of_lt hd, Nat.shiftLeft_eq]
    · rw [Nat.add_comm, Nat.mul_comm]
    · rw [Nat.shiftLeft_eq]
      have : val base ds * 2 ^ bits < base * base := by
        have := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le hv hpow)
          (show 0 < 2 ^ bits by decide)
        simpa using this
      simpa using this

/-- `assign (llong_t l)` stores `l`, without a signed negation. -/
theorem ofLL_spec {l : Int} (h : InLL l) :
    Canonical base (ofLL l) ∧ (ofLL l).toInt base = l := by
  unfold InLL at h
  by_cases hl : 0 ≤ l
  · have hu : ullOfLL l = l.toNat := by
      unfold ullOfLL; rw [Int.emod_eq_of_lt hl (by omega)]
    have hlt : l.toNat < 2 ^ 64 := by omega
    obtain ⟨n1, n2, _⟩ := digitSet_spec hlt
    simp only [ofLL, decide_eq_true hl, if_true, hu]
    refine ⟨⟨n1, fun _ => rfl⟩, ?_⟩
    simp only [BigInt.toInt, BigInt.mag, if_true, n2]
    omega
  · have hu : ullNeg (ullOfLL l) = (-l).toNat := by
      unfold ullOfLL ullNeg
      have : l % 2 ^ 64 = l + 2 ^ 64 := by omega
      rw [this]
      have e : 2 ^ 64 - (l + 2 ^ 64).toNat = (-l).toNat := by omega
      rw [e, Nat.mod_eq_of_lt (by omega)]
    have hlt : (-l).toNat < 2 ^ 64 := by omega
    obtain ⟨n1, n2, _⟩ := digitSet_spec hlt
    have hfalse : decide (0 ≤ l) = false := decide_eq_false hl
    simp only [ofLL, hfalse, Bool.false_eq_true, if_false, hu]
    refine ⟨⟨n1, fun h0 => ?_⟩, ?_⟩
    · exfalso
      have : val base (digitSet (-l).toNat) = 0 := by simp only at h0; rw [h0]; rfl
      omega
    · simp only [BigInt.toInt, BigInt.mag, Bool.false_eq_true, if_false, n2]
      omega

/-- `assign (ullong_t ul)` stores `ul`. -/
theorem ofULL_spec {u : Nat} (h : u < 2 ^ 64) :
    Canonical base (ofULL u) ∧ (ofULL u).toInt base = u := by
  obtain ⟨n1, n2, _⟩ := digitSet_spec h
  refine ⟨⟨n1, fun _ => rfl⟩, ?_⟩
  simp only [ofULL, BigInt.toInt, BigInt.mag, if_true, n2]

/-- The magnitude of a number of `llong_t` (or `ullong_t`) has at most
`small` digits, which `to_ulong ()` reads without overflow. -/
theorem toULong_mag {x : BigInt} (hx : Canonical base x) (h : x.mag base < 2 ^ 64) :
    toULong x.digits = x.mag base := by
  apply toULong_eq hx.1.1
  apply hx.1.length_le (by decide)
  simpa [BigInt.mag] using h

/-- `to_long ()` of a number of `llong_t` gives that number, without a signed
negation. -/
theorem toLL_spec {x : BigInt} (hx : Canonical base x) (h : InLL (x.toInt base)) :
    toLL x = x.toInt base := by
  unfold InLL at h
  unfold toLL
  cases hp : x.positive
  · have hne : x.digits ≠ [] := by
      intro h0; have := hx.2 h0; rw [hp] at this; cases this
    have hpos : 0 < x.mag base := by
      have := hx.1.pow_le hne
      have : 0 < base ^ (x.digits.length - 1) := Nat.pow_pos (by decide)
      unfold BigInt.mag; omega
    simp only [BigInt.toInt, hp, Bool.false_eq_true, if_false] at h ⊢
    rw [toULong_mag hx (by omega)]
    unfold llOfULL ullNeg
    rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega)]
    omega
  · simp only [BigInt.toInt, hp, if_true] at h ⊢
    rw [toULong_mag hx (by omega)]
    unfold llOfULL
    rw [if_pos (by omega)]

/-- `compare (ullong_t b)` compares with `b`. -/
theorem compareULL_spec {x : BigInt} (hx : Canonical base x) {b : Nat}
    (hb : b < 2 ^ 64) : compareULL x b = compare (x.toInt base) (b : Int) := by
  obtain ⟨n1, n2, _⟩ := digitSet_spec hb
  unfold compareULL
  cases hp : x.positive
  · have hne : x.digits ≠ [] := by
      intro h0; have := hx.2 h0; rw [hp] at this; cases this
    have hpos : 0 < x.mag base := by
      have := hx.1.pow_le hne
      have : 0 < base ^ (x.digits.length - 1) := Nat.pow_pos (by decide)
      unfold BigInt.mag; omega
    simp only [Bool.not_false, if_true]
    symm
    rw [Int.compare_eq_lt]
    simp only [BigInt.toInt, hp, Bool.false_eq_true, if_false]
    omega
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]
    have hu := ucompare_eq (by decide : 0 < base) (x := x) (y := ⟨digitSet b, true⟩)
      hx.1 n1
    unfold ucompare at hu
    simp only at hu
    rw [hu]
    simp only [BigInt.toInt, BigInt.mag, hp, if_true, n2]
    generalize val base x.digits = X
    rcases Nat.lt_trichotomy X b with h | h | h
    · rw [Nat.compare_eq_lt.2 h, Int.compare_eq_lt.2 (by omega)]
    · rw [h, Nat.compare_eq_eq.2 rfl, Int.compare_eq_eq.2 rfl]
    · rw [Nat.compare_eq_gt.2 h, Int.compare_eq_gt.2 (by omega)]

/-- `compare (llong_t b)` compares with `b`, without a signed negation. -/
theorem compareLL_spec {x : BigInt} (hx : Canonical base x) {b : Int}
    (hb : InLL b) : compareLL x b = compare (x.toInt base) b := by
  unfold InLL at hb
  unfold compareLL
  by_cases h0 : 0 ≤ b
  · rw [if_pos h0]
    have hu : ullOfLL b = b.toNat := by
      unfold ullOfLL; rw [Int.emod_eq_of_lt h0 (by omega)]
    rw [hu, compareULL_spec hx (by omega)]
    congr 1; omega
  · rw [if_neg h0]
    have hu : ullNeg (ullOfLL b) = (-b).toNat := by
      unfold ullOfLL ullNeg
      have : b % 2 ^ 64 = b + 2 ^ 64 := by omega
      rw [this]
      have e : 2 ^ 64 - (b + 2 ^ 64).toNat = (-b).toNat := by omega
      rw [e, Nat.mod_eq_of_lt (by omega)]
    cases hp : x.positive
    · simp only [Bool.false_eq_true, if_false, hu]
      obtain ⟨n1, n2, _⟩ := digitSet_spec (ul := (-b).toNat) (by omega)
      have hu' := ucompare_eq (by decide : 0 < base) (x := x)
        (y := ⟨digitSet (-b).toNat, true⟩) hx.1 n1
      unfold ucompare at hu'
      simp only at hu'
      have hswap : ∀ o : Ordering, (if x.digits.length < (digitSet (-b).toNat).length
          then Ordering.gt
          else if x.digits.length > (digitSet (-b).toNat).length then Ordering.lt
          else (digitCmp x.digits (digitSet (-b).toNat)).swap) =
          (if x.digits.length < (digitSet (-b).toNat).length then Ordering.lt
          else if x.digits.length > (digitSet (-b).toNat).length then Ordering.gt
          else digitCmp x.digits (digitSet (-b).toNat)).swap := by
        intro _
        split
        · rfl
        · split <;> rfl
      rw [hswap .eq, hu']
      simp only [BigInt.toInt, BigInt.mag, hp, Bool.false_eq_true, if_false, n2]
      generalize val base x.digits = X
      rcases Nat.lt_trichotomy X (-b).toNat with h | h | h
      · rw [Nat.compare_eq_lt.2 h, Int.compare_eq_gt.2 (by omega)]; rfl
      · rw [h, Nat.compare_eq_eq.2 rfl, Int.compare_eq_eq.2 (by omega)]; rfl
      · rw [Nat.compare_eq_gt.2 h, Int.compare_eq_lt.2 (by omega)]; rfl
    · simp only [if_true]
      symm
      rw [Int.compare_eq_gt]
      simp only [BigInt.toInt, hp, if_true]
      omega

/-! ## Division in `ullong_t` -/

/-- The case `x.is_ulong ()` of `div`, `operator/=` and `operator%=`, which
computes `x.to_ulong () / y.to_ulong ()` (or `%`) in `ullong_t` and stores
it with `digit_set`, divides the magnitudes, as the model of these functions
does. -/
theorem ulong_case {xd yd : List Nat} (hx : Normal base xd) (hy : Normal base yd)
    (hxl : xd.length ≤ small) (hyl : yd.length ≤ small) :
    digitSet (toULong xd / toULong yd) = ofNat base (val base xd / val base yd) ∧
    digitSet (toULong xd % toULong yd) = ofNat base (val base xd % val base yd) := by
  rw [toULong_eq hx.1 hxl, toULong_eq hy.1 hyl]
  have hv : val base xd < 2 ^ 64 := by
    have := val_lt_pow hx.1
    have : base ^ xd.length ≤ base ^ small := Nat.pow_le_pow_right (by decide) hxl
    simp only [small, base, bits] at *
    omega
  exact ⟨digitSet_eq_ofNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv),
    digitSet_eq_ofNat (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hv)⟩

/-! ## The operators with an `llong_t` or `ullong_t` operand -/

/-- `operator/= (llong_t y)`: `digit_set_signed (y, yb, yl, pos); return
*this /= BigInt (yb, yl, pos);`. -/
def divAssignLL (x : BigInt) (y : Int) : BigInt := divAssign base small x (ofLL y)

/-- `operator%= (llong_t y)`. -/
def modAssignLL (x : BigInt) (y : Int) : BigInt := modAssign base small x (ofLL y)

/-- `operator/= (ullong_t uy)`: `digit_set (uy, yb, yl); return *this /= BigInt
(yb, yl, true);`. -/
def divAssignULL (x : BigInt) (y : Nat) : BigInt := divAssign base small x (ofULL y)

/-- `operator%= (ullong_t uy)`. -/
def modAssignULL (x : BigInt) (y : Nat) : BigInt := modAssign base small x (ofULL y)

/-- `operator/=` and `operator%=` with an `llong_t` operand `y` other than
zero divide by `y`, as `div_spec` states, and keep the invariant. -/
theorem assignLL_spec {x : BigInt} (hx : Canonical base x) {y : Int} (hy : InLL y)
    (hy0 : y ≠ 0) :
    let q := divAssignLL x y
    let r := modAssignLL x y
    (x.toInt base = q.toInt base * y + r.toInt base ∧
      (r.toInt base).natAbs < y.natAbs ∧
      (r.toInt base = 0 ∨ (r.toInt base < 0 ↔ x.toInt base < 0))) ∧
    Canonical base q ∧ Canonical base r := by
  intro q r
  obtain ⟨hc, hv⟩ := ofLL_spec hy
  have hne : (ofLL y).digits ≠ [] := by
    intro h0
    have : (ofLL y).toInt base = 0 := by
      simp only [BigInt.toInt, BigInt.mag, h0, val_nil]; split <;> rfl
    omega
  have hs := assign_spec (small := small) (by decide) hx.1 hc.1 hne
  have hcan := assign_canonical (small := small) (by decide) hx hc hne
  rw [hv] at hs
  exact ⟨hs, hcan⟩

/-- The same for an `ullong_t` operand. -/
theorem assignULL_spec {x : BigInt} (hx : Canonical base x) {y : Nat}
    (hy : y < 2 ^ 64) (hy0 : y ≠ 0) :
    let q := divAssignULL x y
    let r := modAssignULL x y
    (x.toInt base = q.toInt base * y + r.toInt base ∧
      (r.toInt base).natAbs < y ∧
      (r.toInt base = 0 ∨ (r.toInt base < 0 ↔ x.toInt base < 0))) ∧
    Canonical base q ∧ Canonical base r := by
  intro q r
  obtain ⟨hc, hv⟩ := ofULL_spec hy
  have hne : (ofULL y).digits ≠ [] := by
    intro h0
    have : (ofULL y).toInt base = 0 := by
      simp only [BigInt.toInt, BigInt.mag, h0, val_nil]; split <;> rfl
    omega
  have hs := assign_spec (small := small) (by decide) hx.1 hc.1 hne
  have hcan := assign_canonical (small := small) (by decide) hx hc hne
  rw [hv] at hs
  exact ⟨hs, hcan⟩

end Machine

end BigIntDiv
