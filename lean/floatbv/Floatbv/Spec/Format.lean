/-
Module: IEEE 754 binary formats and what a bit pattern denotes

`ieee_float_spect` (`src/util/ieee_float.h`) is a pair `(f, e)`: `f`
fraction bits without the hidden bit, `e` exponent bits, and a sign bit on
top; `bias() = 2^(e-1) - 1`, `max_exponent() = 2^e - 1`.  The x86 extended
format (`x86_extended`) is not supported by `float_utilst` and not modelled.

A pattern denotes NaN, an infinity, or a finite value.  Finite values are
represented exactly, as a sign and a natural number `N` scaled by the
smallest subnormal, `2^(1 - bias - f)`:

* exponent field `E = 0` (zero or subnormal): `N = F`;
* `0 < E < 2^e - 1` (normal): `N = (2^f + F) * 2^(E - 1)`.

Both `+0` and `-0` have `N = 0`.  This module models no code; it is what
the theorems are stated in.
-/

import Flattening

namespace Floatbv

open Flattening

/-- `ieee_float_spect` without the x86 flag. -/
structure FSpec where
  f : Nat
  e : Nat
  hf : 1 ≤ f
  he : 2 ≤ e

namespace FSpec

variable (sp : FSpec)

/-- `bias()` -/
def bias : Nat := 2 ^ (sp.e - 1) - 1

/-- `width()` -/
def width : Nat := sp.f + sp.e + 1

/-- `max_exponent()`, the exponent field of infinities and NaNs. -/
def maxExp : Nat := 2 ^ sp.e - 1

end FSpec

/-- What a floating-point bit pattern denotes. -/
inductive FVal where
  | nan
  | inf (neg : Bool)
  /-- `(-1)^neg * N * 2^(1 - bias - f)` -/
  | fin (neg : Bool) (N : Nat)
  deriving DecidableEq, Repr

/-- The scaled magnitude of a finite pattern with exponent field `E` and
fraction field `F`. -/
def scaledMag (f E F : Nat) : Nat := if E = 0 then F else (2 ^ f + F) * 2 ^ (E - 1)

/-- The fields of a pattern (least significant bit first). -/
def fracField (sp : FSpec) (bs : List Bool) : Nat := val (bs.take sp.f)
def expField (sp : FSpec) (bs : List Bool) : Nat := val ((bs.drop sp.f).take sp.e)
def signField (bs : List Bool) : Bool := msb bs

/-- What a pattern of `width` bits denotes. -/
def decode (sp : FSpec) (bs : List Bool) : FVal :=
  let E := expField sp bs
  let F := fracField sp bs
  if E = sp.maxExp then (if F = 0 then FVal.inf (signField bs) else FVal.nan)
  else FVal.fin (signField bs) (scaledMag sp.f E F)

/-- What a vector of literals denotes under an assignment. -/
def decodeBv (sp : FSpec) (σ : Asg) (bv : Bv) : FVal := decode sp (bits σ bv)

namespace FVal

def isNaN : FVal → Bool
  | nan => true
  | _ => false

def isInf : FVal → Bool
  | inf _ => true
  | _ => false

/-- `+0` or `-0`. -/
def isZero : FVal → Bool
  | fin _ 0 => true
  | _ => false

/-- The value of a finite pattern, scaled by `2^(bias + f - 1)`. -/
def signedMag (neg : Bool) (N : Nat) : Int := if neg then -(N : Int) else N

/-- IEEE equality: NaN equals nothing, `+0 = -0`. -/
def feq : FVal → FVal → Bool
  | fin s N, fin t M => signedMag s N == signedMag t M
  | inf s, inf t => s == t
  | _, _ => false

/-- IEEE `<`: NaN is unordered, `-inf < finite < +inf`. -/
def flt : FVal → FVal → Bool
  | fin s N, fin t M => decide (signedMag s N < signedMag t M)
  | fin _ _, inf t => !t
  | inf s, fin _ _ => s
  | inf s, inf t => s && !t
  | _, _ => false

/-- IEEE `<=`. -/
def fle (x y : FVal) : Bool := flt x y || feq x y

end FVal

/-- The relations of `float_utilst::relation`. -/
inductive Relt where
  | lt
  | le
  | eq
  | gt
  | ge
  deriving DecidableEq, Repr

/-- What `relation(x, rel, y)` is to compute. -/
def relSpec : Relt → FVal → FVal → Bool
  | .lt, x, y => FVal.flt x y
  | .le, x, y => FVal.fle x y
  | .eq, x, y => FVal.feq x y
  | .gt, x, y => FVal.flt y x
  | .ge, x, y => FVal.fle y x

end Floatbv
