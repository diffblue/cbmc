/-
Module: What it means for an encoding to be correct

Every function of `bv_utilst` that takes the `propt` maps a state to a
result and a new state.  `Encodes P s r Q R` is the claim made about one
such call, started in state `s` with result `r`:

* `sound`: every model of the new constraints satisfies the old ones, the
  *assumption* `Q`, and the *relation* `R` between inputs and outputs.  For
  `adder` the relation says that the sum is the sum; for `equal` that the
  literal is true iff the vectors are equal.
* `ext`: every model of the old constraints that satisfies `Q` extends to a
  model of the new ones.  So the encoding removes exactly the assignments
  that violate `Q`, and no others.

Most functions have `Q = True`: they only *define* new literals.  The
exceptions are the ones that are meant to restrict: `adder_no_overflow`
assumes there is no overflow, `set_equal` that the vectors are equal, and so
on.  `sound` alone would allow an encoding that is unsatisfiable, and
`ext` alone one that computes nothing; together they say the encoding is
the function `R` describes, under the assumption `Q`.

Bit-vectors are lists, so the claims include lengths, and the outputs are
`Below` the new variable count: they can be fed to further gates.
-/

import Flattening.Spec.Prop

namespace Flattening

/-- The call of a `bv_utilst` function, started in `s` and returning `r`,
encodes `R` under the assumption `Q`. -/
structure Encodes (P : PropIface) {α : Type} [HasBelow α] (s : P.St)
    (r : α × P.St) (Q : Asg → Prop) (R : Asg → α → Prop) : Prop where
  next_le : P.next s ≤ P.next r.2
  below : HasBelow.below (P.next r.2) r.1
  isLocal : P.Local s → P.Local r.2
  sound : ∀ σ, P.sat r.2 σ → P.sat s σ ∧ Q σ ∧ R σ r.1
  ext : P.Local s → ∀ σ, P.sat s σ → Q σ →
    ∃ σ', Agree (P.next s) σ σ' ∧ P.sat r.2 σ'

/-- `Q` depends only on the variables below `n`: it is a statement about the
inputs. -/
def InputOnly (n : Nat) (Q : Asg → Prop) : Prop :=
  ∀ σ σ', Agree n σ σ' → Q σ → Q σ'

end Flattening
