/-
Module: Semantics of the `exprt` operators that `float_bv.cpp` builds

`float_bvt` (`src/solvers/floatbv/float_bv.cpp`) does not emit literals; it
builds bit-vector *expressions* (`if_exprt`, `extractbits_exprt`,
`concatenation_exprt`, `typecast_exprt`, `plus_exprt`, `shl_exprt`, ...) that
the SMT back end or `boolbvt` converts later.  This module says what each
operator the file uses means on bit-vector values.  It follows
`doc/LEAN-FOR-EBMC.md` §5: generic `irept` is not modelled, only the
operators used, each with the type information it needs.  It models no code
of `float_bv.cpp`; it is the vocabulary `Impl/` is written in, and the one
place where a reader has to check CBMC's conventions.

## Representation

A value of a bit-vector type (`unsignedbv`, `signedbv`, `bv`, `floatbv`) is
a `BV`: a width `w` and a natural number `v`, well formed when `v < 2^w`.
The bit pattern is the binary expansion of `v`, least significant bit
first, so `BV.bits` agrees with `bvt` (`natBits`) of `../flattening`.

Signedness is *not* part of the value, as it is not part of the bit pattern
in CBMC: it is a property of the operand's type that an operator consults.
Every operator below that depends on it takes it as an argument or has a
signed variant (`slt`, `toInt`, `resize true`, `isNeg`).  I chose `Nat`
plus a width over `List Bool` because every operator `float_bv.cpp` uses
besides bitwise `and`/`or`/`xor`/`not` is arithmetic modulo `2^w`, and
`omega` and `Nat.testBit` do the rest; the bridge to the `List Bool`
specification of `../floatbv` (`decode`) is `BV.bits` with `val_natBits`.
Every operation returns a well formed value (`BV.Wf`) when its operands
are, with the widths the C++ gives the result type.

Booleans (`and_exprt`, `or_exprt`, `not_exprt`, `if_exprt` with a boolean
condition, `equal_exprt`, `notequal_exprt`, `binary_relation_exprt`,
`sign_exprt`, `extractbit_exprt`) are `Bool`.

## What was pinned down, and where

* `typecast_exprt` between integer types (`boolbv_typecast.cpp`,
  `type_conversion`, case `IS_UNSIGNED`/`IS_SIGNED`, source
  `IS_UNSIGNED`/`IS_SIGNED`): bit `i` of the result is bit `i` of the
  source when `i < src_width`; above that it is the source sign bit
  **when the source type is signed** and `0` otherwise, *whatever the
  destination type is* (`((short)(ulong)(short)-1) == -1`).  A narrower
  destination truncates.  This is `resize`.  A `bv`-typed source, or a
  `bv`/`floatbv` destination, only truncates (`INVARIANT(src_width >=
  dest_width)`): `typecast_exprt(src, bv_typet)` of a float, and
  `typecast_exprt(bv, floatbv)` in `pack`, are the identity on the
  pattern.
* `extractbits_exprt(src, lower, type)` (`boolbv_extractbits.cpp`): bits
  `lower .. lower + width(type) - 1` of `src`, least significant first;
  the C++ checks the range with `DATA_INVARIANT`.  `extractbit_exprt(src,
  i)` is bit `i`; **out of range it is a fresh variable**
  (`boolbv_extractbit.cpp`), so every use must be in range, and
  `extractbit` below is only specified (`Wf`) in range.
* `concatenation_exprt` (`boolbv_concatenation.cpp`): the **first** operand
  is the most significant (`offset` counts down from the width).
* `plus`, `minus`, `mult`, `unary_minus`, `shl`: modulo `2^w`, the same for
  signed and unsigned operands.  `abs_exprt` of a signed value is
  `bv_utilst::absolute_value`: `-x` when the sign bit is set, so `abs`
  of the most negative value is itself, read as the unsigned `2^(w-1)`.
* `lt`/`ge`/... (`boolbv_bv_rel.cpp`): signed comparison when the operand
  type is `signedbv`, unsigned otherwise.
* `sign_exprt` (`boolbv.cpp`): the sign bit for `signedbv`/`floatbv`,
  `false` for `unsignedbv`; no conversion for `bv`.
* `lshr_exprt`/`shl_exprt` (`boolbv_shift.cpp`, `bv_utilst::shift`): the
  distance operand is read as an **unsigned** number of its own width, so
  a negative signed distance is a huge one and shifts every bit out.  A
  distance of at least the width gives `0`.  This holds only for
  distances below `2^31` when constant and operand widths up to 64 when
  symbolic; finding F1 of `lean/flattening/AUDIT.md` is that beyond
  that the C++ shifts by `0` instead.  `float_bv.cpp` never gets there
  (`FloatBv.Spec.ExprSem.shift_small`); `lshr`/`shl` here are the exact
  semantics, and the precondition is stated where used.
-/

import Floatbv

namespace FloatBv

open Flattening Floatbv

/-- A bit-vector value: the width of its type and the number its bits spell
(least significant first).  Well formed (`Wf`) when `v < 2^w`. -/
structure BV where
  w : Nat
  v : Nat
  deriving DecidableEq, Repr

namespace BV

/-- The value fits the width. -/
def Wf (a : BV) : Prop := a.v < 2 ^ a.w

/-- The bit pattern, least significant bit first (`bvt` order). -/
def bits (a : BV) : List Bool := natBits a.w a.v

/-- `from_integer(n, type)` for a bit-vector type of width `w`: the
two's-complement pattern of `n`.  (`n` is wrapped, as `integer2bvrep`
does for negative `n`.) -/
def ofInt (w : Nat) (n : Int) : BV := ⟨w, (n % (2 ^ w : Nat)).toNat⟩

/-- `from_integer(n, type)` for a natural `n`. -/
def ofNat (w n : Nat) : BV := ⟨w, n % 2 ^ w⟩

/-- The sign bit is set: the pattern is negative if read as signed. -/
def isNeg (a : BV) : Bool := decide (0 < a.w ∧ 2 ^ (a.w - 1) ≤ a.v)

/-- The two's-complement number the pattern spells (`signedbv`). -/
def toInt (a : BV) : Int := (a.v : Int) - if a.isNeg then (2 : Int) ^ a.w else 0

/-- `typecast_exprt` between integer types: truncate, or extend by the
source sign bit if the *source* type is signed, by `0` otherwise. -/
def resize (srcSigned : Bool) (a : BV) (w : Nat) : BV :=
  if w ≤ a.w then ⟨w, a.v % 2 ^ w⟩
  else if srcSigned && a.isNeg then ⟨w, a.v + 2 ^ w - 2 ^ a.w⟩
  else ⟨w, a.v⟩

/-- `plus_exprt`, `minus_exprt`, `mult_exprt`, `unary_minus_exprt`, on
operands of the same type. -/
def add (a b : BV) : BV := ⟨a.w, (a.v + b.v) % 2 ^ a.w⟩
def sub (a b : BV) : BV := ⟨a.w, (a.v + (2 ^ a.w - b.v % 2 ^ a.w)) % 2 ^ a.w⟩
def mul (a b : BV) : BV := ⟨a.w, (a.v * b.v) % 2 ^ a.w⟩
def neg (a : BV) : BV := ⟨a.w, (2 ^ a.w - a.v % 2 ^ a.w) % 2 ^ a.w⟩

/-- `abs_exprt` of a `signedbv` (`bv_utilst::absolute_value`). -/
def abs (a : BV) : BV := if a.isNeg then a.neg else a

/-- `bitand_exprt`, `bitor_exprt`, `bitxor_exprt`, `bitnot_exprt`. -/
def band (a b : BV) : BV := ⟨a.w, a.v &&& b.v⟩
def bor (a b : BV) : BV := ⟨a.w, a.v ||| b.v⟩
def bxor (a b : BV) : BV := ⟨a.w, a.v ^^^ b.v⟩
def bnot (a : BV) : BV := ⟨a.w, 2 ^ a.w - 1 - a.v % 2 ^ a.w⟩

/-- `shl_exprt(a, d)` and `lshr_exprt(a, d)` where the distance operand `d`
is read as an unsigned number (`d.v`); see the header on large distances. -/
def shl (a : BV) (d : Nat) : BV := ⟨a.w, (a.v * 2 ^ d) % 2 ^ a.w⟩
def lshr (a : BV) (d : Nat) : BV := ⟨a.w, a.v / 2 ^ d⟩

/-- `extractbits_exprt(a, lo, type of width w)`. -/
def extractbits (a : BV) (lo w : Nat) : BV := ⟨w, (a.v / 2 ^ lo) % 2 ^ w⟩

/-- `extractbit_exprt(a, i)`, for `i < a.w`. -/
def extractbit (a : BV) (i : Nat) : Bool := (a.v / 2 ^ i) % 2 == 1

/-- `concatenation_exprt({hi, lo}, type)`: the first operand is the most
significant. -/
def concat (hi lo : BV) : BV := ⟨hi.w + lo.w, hi.v * 2 ^ lo.w + lo.v⟩

/-- `concatenation_exprt` of any number of operands, the first
most significant. -/
def concatList : List BV → BV
  | [] => ⟨0, 0⟩
  | [a] => a
  | a :: rest => concat a (concatList rest)

/-- `equal_exprt`, `notequal_exprt` are `==` and `!=` on `BV` (same width). -/
def ult (a b : BV) : Bool := decide (a.v < b.v)
def uge (a b : BV) : Bool := decide (b.v ≤ a.v)
/-- `lt` and `ge` on `signedbv` operands. -/
def slt (a b : BV) : Bool := decide (a.toInt < b.toInt)
def sge (a b : BV) : Bool := decide (b.toInt ≤ a.toInt)

/-- `sign_exprt` of a `signedbv` or `floatbv` operand. -/
def sign (a : BV) : Bool := a.isNeg

/-- Big-endian bool: `true_exprt` as a one-bit value, `typecast` from
`bool`. -/
def ofBool (b : Bool) : BV := ⟨1, b.toNat⟩

/-! ### The operators return well formed values -/

theorem wf_ofNat (w n : Nat) : (ofNat w n).Wf := Nat.mod_lt _ (Nat.two_pow_pos w)

theorem wf_ofInt (w : Nat) (n : Int) : (ofInt w n).Wf := by
  unfold ofInt Wf
  show (n % ((2 ^ w : Nat) : Int)).toNat < 2 ^ w
  have hp := Nat.two_pow_pos w
  generalize 2 ^ w = p at *
  have h1 := Int.emod_nonneg n (b := (p : Int)) (by omega)
  have h2 := Int.emod_lt_of_pos n (b := (p : Int)) (by omega)
  omega

theorem bits_length (a : BV) : a.bits.length = a.w := length_natBits _ _

theorem val_bits (a : BV) : val a.bits = a.v % 2 ^ a.w := val_natBits _ _

end BV

end FloatBv
