import BigIntDiv.Div

/-!
# `BigInt::operator/= (y)` and `BigInt::operator%= (y)`

`operator/=` and `operator%=` (and hence `operator/` and `operator%`) repeat
the division algorithm of `BigInt::div` instead of calling it.  They are
modelled here case by case, as `div` is, and `divAssign_eq` and
`modAssign_eq` show that they compute the quotient and the remainder of
`div`, so that `div_spec` and `div_canonical` hold for them, too
(`assign_spec`, `assign_canonical`).
-/

namespace BigIntDiv

/-- `BigInt::adjust()`: drop the most significant zero digits, and make zero
positive. -/
def adjust (x : BigInt) : BigInt :=
  ⟨strip x.digits, (strip x.digits).length == 0 || x.positive⟩

/-- `BigInt::negate()`: flip the sign of a number other than zero. -/
def negate (x : BigInt) : BigInt :=
  ⟨x.digits, if x.digits.length == 0 then x.positive else !x.positive⟩

/-- `set_sign: if (!y.positive) negate ();` -/
def setSign (y z : BigInt) : BigInt := if !y.positive then negate z else z

/-- The general case of `operator/=`: the scaling of `div`, then
`length = al - bl; digit_div (a, b, bl, digit, length);`. -/
def divAssignLong (B : Nat) (xd yd : List Nat) : List Nat :=
  let s := scale B (yd.getD (yd.length - 1) 0)
  let ab : List Nat × List Nat :=
    if s ≠ 1 then
      let ma := mulDigit B s xd
      (if ma.2 ≠ 0 then ma.1 ++ [ma.2] else ma.1, (mulDigit B s yd).1)
    else (xd, yd)
  let a := if ab.2.getD (ab.2.length - 1) 0 ≤ ab.1.getD (ab.1.length - 1) 0
    then ab.1 ++ [0] else ab.1
  let b := ab.2
  let ql := a.length - b.length
  (longDiv B b (a.take ql) (a.drop ql)).1

/-- `BigInt::operator/= (y)` on `x`, for `y` other than zero: after the
case analysis, `adjust ();` and, at `set_sign:`, `if (!y.positive)
negate ();`. -/
def divAssign (B small : Nat) (x y : BigInt) : BigInt :=
  match ucompare x y with
  | .lt => ⟨[], true⟩
  | .eq => setSign y ⟨[1], x.positive⟩
  | .gt =>
    let qd : List Nat :=
      if x.digits.length ≤ small then
        ofNat B (val B x.digits / val B y.digits)
      else if y.digits.length = 1 then
        (divDigit B (y.digits.getD 0 0) x.digits).1
      else divAssignLong B x.digits y.digits
    setSign y (adjust ⟨qd, x.positive⟩)

/-- The general case of `operator%=`: the scaling of `div`, in place, then
`digit_div (a, b, bl, 0, al - bl); length = bl; adjust ();` and
`digit_div (digit, length, scale); adjust ();` (the second `adjust ()`
follows the case analysis in the C code). -/
def modAssignLong (B : Nat) (xd yd : List Nat) : List Nat :=
  let s := scale B (yd.getD (yd.length - 1) 0)
  let ab : List Nat × List Nat :=
    if s ≠ 1 then
      let ma := mulDigit B s xd
      (if ma.2 ≠ 0 then ma.1 ++ [ma.2] else ma.1, (mulDigit B s yd).1)
    else (xd, yd)
  let a := if ab.2.getD (ab.2.length - 1) 0 ≤ ab.1.getD (ab.1.length - 1) 0
    then ab.1 ++ [0] else ab.1
  let b := ab.2
  let ql := a.length - b.length
  let r := longDiv B b (a.take ql) (a.drop ql)
  let rem := strip r.2
  if s ≠ 1 then (divDigit B s rem).1 else rem

/-- `BigInt::operator%= (y)` on `x`, for `y` other than zero: after the
case analysis, `adjust (); if (length == 0) positive = true;`. -/
def modAssign (B small : Nat) (x y : BigInt) : BigInt :=
  match ucompare x y with
  | .lt => x
  | .eq => ⟨[], true⟩
  | .gt =>
    let rd : List Nat :=
      if x.digits.length ≤ small then
        ofNat B (val B x.digits % val B y.digits)
      else if y.digits.length = 1 then
        [(divDigit B (y.digits.getD 0 0) x.digits).2]
      else modAssignLong B x.digits y.digits
    adjust ⟨rd, x.positive⟩

theorem divAssignLong_eq (B : Nat) (xd yd : List Nat) :
    divAssignLong B xd yd = (divLong B xd yd).1 := rfl

theorem modAssignLong_eq {B : Nat} {xd yd : List Nat}
    (h : Normal B (divLong B xd yd).2) :
    strip (modAssignLong B xd yd) = (divLong B xd yd).2 :=
  strip_eq_dropLastZero h

/-- `operator/=` computes the quotient of `div`. -/
theorem divAssign_eq (B small : Nat) (x y : BigInt) :
    divAssign B small x y = (div B small x y).1 := by
  obtain ⟨xd, xp⟩ := x
  obtain ⟨yd, yp⟩ := y
  unfold divAssign div
  cases ucompare ⟨xd, xp⟩ ⟨yd, yp⟩ with
  | lt => rfl
  | eq => cases xp <;> cases yp <;> rfl
  | gt =>
    simp only [setSign, negate, adjust, divAssignLong_eq]
    have hA : (if xd.length ≤ small then ofNat B (val B xd / val B yd)
        else if yd.length = 1 then (divDigit B (yd.getD 0 0) xd).1
        else (divLong B xd yd).1) =
      (if xd.length ≤ small then
        (ofNat B (val B xd / val B yd), ofNat B (val B xd % val B yd))
      else if yd.length = 1 then
        let r := divDigit B (yd.getD 0 0) xd
        (r.1, if r.2 = 0 then [] else [r.2])
      else divLong B xd yd).1 := by
      split
      · rfl
      · split <;> rfl
    rw [← hA]
    generalize strip (if xd.length ≤ small then ofNat B (val B xd / val B yd)
        else if yd.length = 1 then (divDigit B (yd.getD 0 0) xd).1
        else (divLong B xd yd).1) = q
    cases xp <;> cases yp <;> cases q <;> rfl

/-- `operator%=` computes the remainder of `div`. -/
theorem modAssign_eq {B small : Nat} (hB : 2 ≤ B) {x y : BigInt}
    (hx : Normal B x.digits) (hy : Normal B y.digits) (hy0 : y.digits ≠ []) :
    modAssign B small x y = (div B small x y).2 := by
  have hc := ucompare_eq (by omega : 0 < B) hx hy
  have hn := div_gt_normal (small := small) hB hx hy hy0
  obtain ⟨xd, xp⟩ := x
  obtain ⟨yd, yp⟩ := y
  unfold modAssign div
  cases h : ucompare ⟨xd, xp⟩ ⟨yd, yp⟩ with
  | lt => rfl
  | eq => rfl
  | gt =>
    rw [hc] at h
    have hn' := hn (Nat.compare_eq_gt.mp h)
    simp only at hn' hy0 ⊢
    simp only [adjust]
    have hr : strip (if xd.length ≤ small then ofNat B (val B xd % val B yd)
        else if yd.length = 1 then [(divDigit B (yd.getD 0 0) xd).2]
        else modAssignLong B xd yd) =
      (if xd.length ≤ small then
        (ofNat B (val B xd / val B yd), ofNat B (val B xd % val B yd))
      else if yd.length = 1 then
        let r := divDigit B (yd.getD 0 0) xd
        (r.1, if r.2 = 0 then [] else [r.2])
      else divLong B xd yd).2 := by
      split
      · exact strip_of_normal (ofNat_normal hB _)
      · split
        · rfl
        · rename_i h1 h2
          simp only [h1, h2, if_false] at hn'
          exact modAssignLong_eq hn'.2
    rw [hr]

/-- `operator/=` and `operator%=` divide as `div_spec` states. -/
theorem assign_spec {B small : Nat} (hB : 2 ≤ B) {x y : BigInt}
    (hx : Normal B x.digits) (hy : Normal B y.digits) (hy0 : y.digits ≠ []) :
    let q := divAssign B small x y
    let r := modAssign B small x y
    x.toInt B = q.toInt B * y.toInt B + r.toInt B ∧
    (r.toInt B).natAbs < (y.toInt B).natAbs ∧
    (r.toInt B = 0 ∨ (r.toInt B < 0 ↔ x.toInt B < 0)) := by
  intro q r
  simp only [q, r, divAssign_eq, modAssign_eq hB hx hy hy0]
  exact div_spec hB hx hy hy0

/-- `operator/=` and `operator%=` maintain the invariant of `BigInt`. -/
theorem assign_canonical {B small : Nat} (hB : 2 ≤ B) {x y : BigInt}
    (hx : Canonical B x) (hy : Canonical B y) (hy0 : y.digits ≠ []) :
    Canonical B (divAssign B small x y) ∧ Canonical B (modAssign B small x y) := by
  rw [divAssign_eq, modAssign_eq hB hx.1 hy.1 hy0]
  exact div_canonical hB hx hy hy0

end BigIntDiv
