/-
Module: Exact values, rounding modes, and IEEE 754 rounding

The arithmetic of `float_utilst` computes an exact intermediate result in
"unpacked" form (`unbiased_floatt`: a sign, flags, a fraction with the
binary point after its top bit, and a signed exponent) and then rounds it
(`round_and_pack`).  This module says what the intermediate denotes
(`XVal`) and what correct rounding to a format is (`roundVal`), following
IEEE 754-2019 §4.3 and §7.4.  It models no code.

Rounding is stated directly on integers: the exact finite value is
`(-1)^s * M * 2^X`, with `M` and `X` integers; the result is a scaled
magnitude `N` (the value is `N * 2^(1 - bias - f)`, as in `Spec/Format.lean`),
or an infinity on overflow.
-/

import Floatbv.Spec.Format

namespace Floatbv

open Flattening

/-- `ieee_floatt::rounding_modet`, without `UNKNOWN` and `NONDETERMINISTIC`.
The numbers are the values `__CPROVER_rounding_mode` takes. -/
inductive RM where
  | even      -- ROUND_TO_EVEN = 0
  | minusInf  -- ROUND_TO_MINUS_INF = 1
  | plusInf   -- ROUND_TO_PLUS_INF = 2
  | zero      -- ROUND_TO_ZERO = 3
  | away      -- ROUND_TO_AWAY = 4
  deriving DecidableEq, Repr

/-- An exact value: what an unpacked intermediate result denotes. -/
inductive XVal where
  | nan
  | inf (neg : Bool)
  /-- `(-1)^neg * M * 2^X` -/
  | fin (neg : Bool) (M : Nat) (X : Int)
  deriving DecidableEq, Repr

namespace FSpec

variable (sp : FSpec)

/-- The exponent of the smallest subnormal, `1 - bias - f`. -/
def qmin : Int := 1 - (sp.bias : Int) - sp.f

/-- The largest finite scaled magnitude: exponent field `maxExp - 1`, all
fraction bits set. -/
def maxN : Nat := scaledMag sp.f (sp.maxExp - 1) (2 ^ sp.f - 1)

end FSpec

/-- Whether to round the magnitude up, given the sign, the lowest kept bit,
and the dropped bits `r` out of `2^d` (`d ≥ 1`). -/
def roundUp (rm : RM) (neg : Bool) (m0 r d : Nat) : Bool :=
  let half := 2 ^ (d - 1)
  match rm with
  | .even => decide (r > half) || (decide (r = half) && m0 % 2 == 1)
  | .away => decide (r ≥ half)
  | .zero => false
  | .plusInf => !neg && decide (r > 0)
  | .minusInf => neg && decide (r > 0)

/-- Whether an overflow rounds to infinity (IEEE 754 §7.4); otherwise it
rounds to the largest finite magnitude. -/
def overflowToInf (rm : RM) (neg : Bool) : Bool :=
  match rm with
  | .even => true
  | .away => true
  | .zero => false
  | .plusInf => !neg
  | .minusInf => neg

/-- The scaled magnitude of `M * 2^X` rounded to the format, before the
overflow check: the result has `f + 1` significant bits, or fewer at the
bottom of the subnormal range. -/
def roundMag (sp : FSpec) (rm : RM) (neg : Bool) (M : Nat) (X : Int) : Nat :=
  if M = 0 then 0
  else
    let q : Int := max sp.qmin (X + (Nat.log2 M + 1 : Nat) - (sp.f + 1 : Nat))
    if q ≤ X then M * 2 ^ (X - sp.qmin).toNat
    else
      let d := (q - X).toNat
      let m0 := M / 2 ^ d
      let m := m0 + (roundUp rm neg m0 (M % 2 ^ d) d).toNat
      m * 2 ^ (q - sp.qmin).toNat

/-- Whether an overflow rounds to infinity in `float_utilst::round_exponent`
(`overflow_to_inf`): `round_to_away` is missing, so overflow under
`ROUND_TO_AWAY` gives the largest finite value (finding G1 in `AUDIT.md`). -/
def overflowToInfCpp (rm : RM) (neg : Bool) : Bool :=
  match rm with
  | .even => true
  | .away => false
  | .zero => false
  | .plusInf => !neg
  | .minusInf => neg

/-- Rounding of an exact value to the format, with the overflow behaviour
`ovf` as a parameter. -/
def roundValWith (ovf : RM → Bool → Bool) (sp : FSpec) (rm : RM) : XVal → FVal
  | .nan => .nan
  | .inf s => .inf s
  | .fin s M X =>
    let N := roundMag sp rm s M X
    if N ≤ sp.maxN then .fin s N
    else if ovf rm s then .inf s else .fin s sp.maxN

/-- IEEE 754 rounding of an exact value to the format. -/
def roundVal (sp : FSpec) (rm : RM) : XVal → FVal := roundValWith overflowToInf sp rm

/-- What `float_utilst` computes: `roundVal` with `overflowToInf` replaced
by `overflowToInfCpp`. -/
def roundValCpp (sp : FSpec) (rm : RM) : XVal → FVal := roundValWith overflowToInfCpp sp rm

/-- The literals of `rounding_mode_bitst` denote the mode `rm`: exactly the
one for `rm` is true. -/
structure ModeBits where
  even : Lit
  zero : Lit
  plusInf : Lit
  minusInf : Lit
  away : Lit

def ModeBits.Denotes (mb : ModeBits) (σ : Asg) (rm : RM) : Prop :=
  mb.even.eval σ = decide (rm = .even) ∧ mb.zero.eval σ = decide (rm = .zero) ∧
  mb.plusInf.eval σ = decide (rm = .plusInf) ∧ mb.minusInf.eval σ = decide (rm = .minusInf) ∧
  mb.away.eval σ = decide (rm = .away)

def ModeBits.Below (mb : ModeBits) (n : Nat) : Prop :=
  mb.even.Below n ∧ mb.zero.Below n ∧ mb.plusInf.Below n ∧ mb.minusInf.Below n ∧
  mb.away.Below n

end Floatbv
