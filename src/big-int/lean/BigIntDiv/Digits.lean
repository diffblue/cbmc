/-!
# Digit strings

`BigInt` stores the magnitude as a string of digits in base `B`, least
significant digit first (`onedig_t *digit`, `BigInt::length`).  Here a digit
string is a `List Nat`, and `val B l` is the number it denotes.
-/

namespace BigIntDiv

/-- Normalise products in all hypotheses and the goal (distributivity,
associativity and commutativity), so that `omega` sees equal products as
equal atoms, then call `omega`. -/
macro "nat_omega" : tactic =>
  `(tactic| (try simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm, Nat.mul_one, Nat.one_mul, Nat.mul_zero,
      Nat.zero_mul, Nat.add_zero, Nat.zero_add] at *) <;> omega)

/-- The number that the little-endian digit string `l` denotes in base `B`. -/
def val (B : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + B * val B ds

/-- All digits are less than `B`. -/
def Digits (B : Nat) (l : List Nat) : Prop := ∀ d ∈ l, d < B

@[simp] theorem val_nil (B : Nat) : val B [] = 0 := rfl

@[simp] theorem val_cons (B d : Nat) (ds : List Nat) :
    val B (d :: ds) = d + B * val B ds := rfl

theorem Digits.nil (B : Nat) : Digits B [] := by
  intro d h; cases h

theorem Digits.cons {B d : Nat} {ds : List Nat} (hd : d < B)
    (hds : Digits B ds) : Digits B (d :: ds) := by
  intro x hx
  cases hx with
  | head => exact hd
  | tail _ h => exact hds x h

theorem Digits.head {B d : Nat} {ds : List Nat} (h : Digits B (d :: ds)) :
    d < B := h d (List.Mem.head _)

theorem Digits.tail {B d : Nat} {ds : List Nat} (h : Digits B (d :: ds)) :
    Digits B ds := fun x hx => h x (List.Mem.tail _ hx)

theorem Digits.append {B : Nat} {l₁ l₂ : List Nat} (h₁ : Digits B l₁)
    (h₂ : Digits B l₂) : Digits B (l₁ ++ l₂) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact h₁ x h
  · exact h₂ x h

theorem Digits.left {B : Nat} {l₁ l₂ : List Nat} (h : Digits B (l₁ ++ l₂)) :
    Digits B l₁ := fun x hx => h x (List.mem_append_left _ hx)

theorem Digits.right {B : Nat} {l₁ l₂ : List Nat} (h : Digits B (l₁ ++ l₂)) :
    Digits B l₂ := fun x hx => h x (List.mem_append_right _ hx)

theorem Digits.take {B : Nat} {l : List Nat} (k : Nat) (h : Digits B l) :
    Digits B (l.take k) := fun x hx => h x (List.mem_of_mem_take hx)

theorem Digits.drop {B : Nat} {l : List Nat} (k : Nat) (h : Digits B l) :
    Digits B (l.drop k) := fun x hx => h x (List.mem_of_mem_drop hx)

theorem val_append (B : Nat) (l₁ l₂ : List Nat) :
    val B (l₁ ++ l₂) = val B l₁ + B ^ l₁.length * val B l₂ := by
  induction l₁ with
  | nil => simp
  | cons d ds ih =>
    simp only [List.cons_append, val_cons, ih, List.length_cons, Nat.pow_succ,
      Nat.mul_add, Nat.add_assoc]
    rw [Nat.mul_comm (B ^ ds.length) B, Nat.mul_assoc]

theorem val_take_drop (B k : Nat) (l : List Nat) :
    val B l = val B (l.take k) + B ^ (l.take k).length * val B (l.drop k) := by
  conv => lhs; rw [← List.take_append_drop k l]
  exact val_append B _ _

/-- A digit string denotes a number below `B ^ length`. -/
theorem val_lt_pow {B : Nat} {l : List Nat} (h : Digits B l) :
    val B l < B ^ l.length := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    have hd := h.head
    have hv := ih h.tail
    simp only [val_cons, List.length_cons, Nat.pow_succ]
    -- d + B * v < B ^ n * B, since d < B and v + 1 ≤ B ^ n
    have h1 : B * (val B ds + 1) ≤ B * B ^ ds.length := Nat.mul_le_mul_left B hv
    rw [Nat.mul_add, Nat.mul_one] at h1
    rw [Nat.mul_comm (B ^ ds.length) B]
    omega

@[simp] theorem val_append_zero (B : Nat) (l : List Nat) :
    val B (l ++ [0]) = val B l := by
  simp [val_append]

/-- Leading zeros do not change the value. -/
theorem val_append_zeros (B : Nat) (l : List Nat) (n : Nat) :
    val B (l ++ List.replicate n 0) = val B l := by
  rw [val_append]
  suffices h : val B (List.replicate n 0) = 0 by simp [h]
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- A digit string whose most significant digit is not zero denotes at least
`B ^ (length - 1)`. -/
theorem pow_le_val {B : Nat} {l : List Nat} (d : Nat) (hd : 0 < d) :
    B ^ l.length ≤ val B (l ++ [d]) := by
  rw [val_append]
  simp only [val_cons, val_nil, Nat.mul_zero, Nat.add_zero]
  have : B ^ l.length * 1 ≤ B ^ l.length * d := Nat.mul_le_mul_left _ hd
  omega

end BigIntDiv
