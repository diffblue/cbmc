/-
Module: Literals and bit-vectors of literals

Models `literalt` (`src/solvers/prop/literal.h`) and `bvt`
(`std::vector<literalt>`), and says what a vector of literals denotes under
an assignment: an unsigned number (`toNat`) and a two's-complement number
(`toInt`).  This module models no code of `src/solvers/flattening`; it is
the vocabulary the statements are written in.

* A `literalt` is a variable number and a sign, with the variable number
  `const_var_no()` reserved for the two constants (`literal.h`).  The model
  makes the constants a constructor of their own, so a constant can never be
  mistaken for a variable.  `is_constant()`, `is_true()` and `is_false()`
  are `Lit.isConst`, `Lit.isTrue` and `Lit.isFalse`.
* Equality of literals (`literalt::operator==`, used by `bv_utils` to detect
  `a == b` or `l != const_literal(false)`) is the derived `DecidableEq`: two
  constants are equal iff they have the same value, two variable literals iff
  they have the same variable and sign.  That is what `literal.h` compares
  (`l` packs both).
* `bvt` is `List Lit`, least significant bit first, as everywhere in
  `bv_utils.cpp`.
-/

namespace Flattening

/-- `literalt`.  `var v neg` is variable `v`, negated iff `neg`. -/
inductive Lit where
  | const (b : Bool)
  | var (v : Nat) (neg : Bool)
  deriving DecidableEq, Repr

/-- A truth assignment to the propositional variables. -/
abbrev Asg := Nat → Bool

namespace Lit

/-- `literalt::operator!`. -/
def not : Lit → Lit
  | const b => const (!b)
  | var v n => var v (!n)

/-- `literalt::is_constant()`. -/
def isConst : Lit → Bool
  | const _ => true
  | var _ _ => false

/-- `literalt::is_true()`. -/
def isTrue : Lit → Bool
  | const b => b
  | var _ _ => false

/-- `literalt::is_false()`. -/
def isFalse : Lit → Bool
  | const b => !b
  | var _ _ => false

/-- The value of a literal under an assignment. -/
def eval (σ : Asg) : Lit → Bool
  | const b => b
  | var v n => xor (σ v) n

/-- The literal mentions no variable at or above `n`: it is a constant, or a
variable that the solver had already allocated when it had `n` variables. -/
def Below (n : Nat) : Lit → Prop
  | const _ => True
  | var v _ => v < n

end Lit

/-- `bvt`, least significant bit first. -/
abbrev Bv := List Lit

/-- The unsigned value of a list of bits, least significant bit first. -/
def val : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * val bs

/-- The bits a vector of literals takes under an assignment. -/
def bits (σ : Asg) (bv : Bv) : List Bool := bv.map (Lit.eval σ)

/-- The unsigned value of a vector of literals under an assignment. -/
def toNat (σ : Asg) (bv : Bv) : Nat := val (bits σ bv)

/-- The sign bit (`bv_utilst::sign_bit`, `op.back()`), as a bit; `false` for
the empty vector, on which the C++ has undefined behaviour. -/
def msb (bs : List Bool) : Bool := bs.getLastD false

/-- The two's-complement value of a list of bits. -/
def sval (bs : List Bool) : Int :=
  (val bs : Int) - if msb bs then (2 : Int) ^ bs.length else 0

/-- The two's-complement value of a vector of literals under an assignment. -/
def toInt (σ : Asg) (bv : Bv) : Int := sval (bits σ bv)

/-- The majority of three bits: the carry of a full adder. -/
def maj (x y z : Bool) : Bool := (x && y) || (x && z) || (y && z)

/-- Two assignments agree on the variables below `n`. -/
def Agree (n : Nat) (σ σ' : Asg) : Prop := ∀ v, v < n → σ v = σ' v

/-- Things that mention literals, and the statement that they mention no
variable at or above a bound. -/
class HasBelow (α : Type) where
  below : Nat → α → Prop
  mono : ∀ {n m : Nat} {a : α}, n ≤ m → below n a → below m a

instance : HasBelow Lit where
  below := Lit.Below
  mono := by
    intro n m a h ha
    cases a with
    | const b => trivial
    | var v neg => exact Nat.lt_of_lt_of_le ha h

instance : HasBelow Unit where
  below := fun _ _ => True
  mono := fun _ _ => trivial

instance {α : Type} [HasBelow α] : HasBelow (List α) where
  below := fun n l => ∀ a ∈ l, HasBelow.below n a
  mono := fun h hl a ha => HasBelow.mono h (hl a ha)

instance {α β : Type} [HasBelow α] [HasBelow β] : HasBelow (α × β) where
  below := fun n p => HasBelow.below n p.1 ∧ HasBelow.below n p.2
  mono := fun h hp => ⟨HasBelow.mono h hp.1, HasBelow.mono h hp.2⟩

end Flattening
