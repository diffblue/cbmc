# Lean proof of BigInt::div {#bigint-div-lean}

This directory holds a [Lean 4](https://lean-lang.org/) model of
`BigInt::div` (`src/big-int/bigint.cc`) and a proof that it divides
correctly.  It uses only Lean's core library (no Mathlib), and it is not
built in CI.

## Building

Install Lean with [elan](https://github.com/leanprover/elan); `lean-toolchain`
selects Lean 4.29.0.  Then, in this directory:

    lake build

The build succeeds if and only if all proofs check.  To see that the main
theorem depends on no axioms beyond Lean's standard ones, add
`#print axioms BigIntDiv.div_spec` (or one of the other theorems below) to a
file that imports `BigIntDiv`, and run `lake env lean` on it.

## What is proved

`BigIntDiv.div_spec` (in `BigIntDiv/Div.lean`): for a base `B >= 2`, a
dividend `x` and a divisor `y` other than zero, both with digits below `B`
and without leading zero digits (the invariant `BigInt::adjust()`
maintains), `div` returns `(q, r)` with

- `x = q * y + r`,
- `|r| < |y|`, and
- `r = 0`, or `r` and `x` have the same sign.

Hence `q` is `x / y` rounded towards zero, as in C.  `div_signed` states the
results as signs and magnitudes: `|q| = |x| / |y|` with sign
`x.positive == y.positive`, and `|r| = |x| % |y|` with the sign of `x`.

`BigIntDiv.div_canonical` (in `BigIntDiv/Div.lean`): if `x` and `y` satisfy
the invariant of `BigInt` (`Canonical`: no leading zero digits, and zero is
positive), so do `q` and `r`.

## The model

The model follows `BigInt::div` and the functions it calls, loop by loop:

| C (`bigint.cc`)                         | Lean                        | File          |
|-----------------------------------------|-----------------------------|---------------|
| `digit_mul (b, l, d)`                   | `mulDigit`, `mulDigitAux`   | `Prims.lean`  |
| `digit_div (b, l, d)`                   | `divDigit`                  | `Prims.lean`  |
| `multiply_and_subtract (r, y, l, q)`    | `mulSub`, `mulSubAux`       | `Prims.lean`  |
| `add_back (r, y, l)`                    | `addBack`, `addBackAux`     | `Prims.lean`  |
| `digit_cmp (a, b, n)`                   | `digitCmp`                  | `GuessQ.lean` |
| `guess_q (r, y)`                        | `guessQ`, `guessStart`, `guessT`, `refine` | `GuessQ.lean` |
| loop body of `digit_div (r, y, yl, q, ql)` | `step`                   | `LongDiv.lean`|
| `digit_div (r, y, yl, q, ql)`           | `longDiv`                   | `LongDiv.lean`|
| `normalisation_scale (leading_digit)`   | `scale`                     | `Div.lean`    |
| `BigInt::ucompare (b)`                  | `ucompare`                  | `Div.lean`    |
| `BigInt::adjust ()`                     | `strip`                     | `Div.lean`    |
| `BigInt::assign (ullong_t)`             | `ofNat`                     | `Div.lean`    |
| general case of `BigInt::div`           | `divLong`                   | `Div.lean`    |
| `BigInt::div (x, y)`                    | `div`                       | `Div.lean`    |

Differences between the C code and the model:

- A digit string is a `List Nat`, least significant digit first, instead of
  an array that is updated in place.  `longDiv` forms each window of
  `digit_div (r, y, yl, q, ql)` from the next dividend digit and the
  previous remainder; `step_spec` shows that the window's top digit becomes
  zero, which is why the C code can instead move its window down by one
  digit.
- `twodig_t` arithmetic is `Nat` arithmetic.  The proofs bound the carries,
  so that the intermediate values are below `B * B` and fit in `twodig_t`;
  likewise, the first estimate of `guess_q` and the scale factor are digits,
  so their conversion to `onedig_t` keeps them.
- The case `x.is_ulong()` divides `x.to_ulong()` by `y.to_ulong()`.  Since
  `small` digits fit in `ullong_t`, this is exact, and the model divides
  the magnitudes as numbers.
- Memory management (`discard_and_reserve`, `alloca`) and the check for a divisor
  of zero are not modelled; the theorem assumes `y` is not zero.

The correctness proof does not need the scale factor: `guess_q`'s estimate
is the quotient digit or one more for any divisor whose leading digit is not
zero (`guessQ_bounds`).  The scaling, which according to the C code makes
the divisor's leading digit at least half the base, limits the number of
iterations of `guess_q`'s loop; that bound is not proved here.  The proof
does show that scaling neither overflows the divisor nor changes the
quotient, and that unscaling the remainder is exact and leaves at most one
leading zero digit (`normal_dropLastZero_divDigit`), which is why `div` can
drop just one.

Not covered: the copies of the division algorithm in `operator/=` and
`operator%=`.
