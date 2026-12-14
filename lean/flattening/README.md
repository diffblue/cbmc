# Lean proof: the bit-vector encodings of `bv_utils`

A machine-checked model of the bit-blasting library that every SAT-based
decision procedure in CBMC builds on, `src/solvers/flattening/bv_utils.cpp`,
with proofs that, for **every bit width**, each modelled encoding computes
what its name says and constrains nothing it should not:

* `full_adder`, `carry`, `adder`, `carry_out`, both `add_sub`s,
  `incrementer`, `negate`, `cond_negate`, `absolute_value`, `select`,
  `equal`, `is_zero`, `is_not_zero`, `is_all_ones`, `is_one`, `is_int_min`,
  `overflow_negate`, `overflow_add` and `overflow_sub` (signed and unsigned),
  `saturating_add_sub` (signed and unsigned), `address_bits`;
* `lt_or_le` and `rel`, signed and unsigned, `<` and `<=`, in both the
  compact clause encoding and the `carry_out` encoding;
* `shift` by a constant and the barrel shifter for all five kinds: `<<`,
  logical `>>`, arithmetic `>>` (the signed value divided by `2^D`, rounding
  down) and the two rotations;
* `unsigned_multiplier`, including the negated-constant trick and its
  termination, and `signed_multiplier`;
* `unsigned_divider` and `signed_divider`, including constant folding;
* the no-overflow variants `negate_no_overflow`,
  `cond_negate_no_overflow`, `adder_no_overflow` (signed and unsigned) and
  `unsigned_multiplier_no_overflow`, which constrain exactly the
  assignments without overflow;
* `set_equal`, `build_constant`, `extension`, `extract`, `extract_lsb`,
  `extract_msb`, `concatenate`.

Audited against `src/solvers/flattening` as of the commit that last changed
[`AUDIT.md`](AUDIT.md) — `check-drift.sh` reports anything that has moved
since. Lean 4.36.0, **no external dependencies** (Lean core only, so it
builds offline; Mathlib is deliberately not used).

```bash
cd lean/flattening && lake build                              # about 15 seconds, warning-free
LEAN_PATH=.lake/build/lib/lean lean Axioms.lean               # axiom audit
./check-drift.sh                                              # has the audited C++ moved?
./check-citations.sh                                          # where does each line citation point?
```

For the methodology, and for how CBMC idioms map onto Lean, see
[`LEAN-FOR-EBMC.md`](https://github.com/diffblue/hw-cbmc/blob/main/doc/LEAN-FOR-EBMC.md)
in hw-cbmc. The code-to-model mapping, with pinned line citations, is in
[`AUDIT.md`](AUDIT.md), **including four defects the modelling found**. One
of them (F1, shifts by large distances) gives wrong answers from
`smt2_solver` on valid SMT-LIB input; reproducers are in the audit.

---

## What "correct" means here

Each `bv_utilst` function takes the `propt` state and returns literals and a
new state. `Encodes P s r Q R` (`Spec/Circuit.lean`) is the claim made about
one call:

* **sound**: every model of the new constraints satisfies the old ones, the
  assumption `Q`, and the relation `R` between the values of the input and
  output literals;
* **ext**: every model of the old constraints that satisfies `Q` extends,
  by choosing values for the new variables only, to a model of the new ones.

So an encoding is the function `R` describes and removes exactly the
assignments that violate `Q`. Most functions have `Q = True`. The
exceptions are the ones whose job is to restrict: `adder_no_overflow`
assumes there is no overflow, `set_equal` that the vectors are equal.

Values are `toNat` (unsigned, least significant bit first) and `toInt`
(two's complement), `Spec/Literal.lean`. Results that wrap are stated
modulo `2^n`, e.g. `addSub_enc`:
`toNat r = (toNat a ± toNat b) mod 2^n`.

## What this proof does and does not claim

**It is a proof about the algorithm, not about the C++.** There is no
formal semantics of C++ in Lean. Each `Impl/` module quotes the C++ it
models, and every modelled C++ function names its Lean definition and
theorems in a comment, so the step from code to model is checkable by eye
— but it is an audit, not a mechanised refinement.

**Not modelled** (and therefore not covered by any theorem here):

| Not modelled | Consequence |
|---|---|
| `boolbv*.cpp`, `arrays.cpp`, `bv_pointers.cpp`, `boolbv_map.cpp`, `equality.cpp`, `pointer_logic.cpp`, `boolbv_width.cpp` | The conversion of expressions to `bvt`s, the array theory and the pointer encoding are outside the model. These theorems are about the encodings those converters call. |
| `popcount`, `verilog_bv_has_x_or_z` | `popcount` is modelled (`Impl/Popcount.lean`), and `address_bits`, which fixes its number of stages, is proved (`addressBits_spec`); the stages are not (no theorem says the result is the number of true bits). `verilog_bv_has_x_or_z` is not modelled. |
| `signed_multiplier_no_overflow`, `multiplier_no_overflow` | Modelled without a theorem. `signed_multiplier_no_overflow` has no caller and is over-restrictive (finding F3). |
| the arithmetic `>>` and the rotations by a distance of more than 64 bits | Covered by `shiftBv_aright_enc`, `shiftBv_rotl_enc` and `shiftBv_rotr_enc`, but as for `<<` the theorems are about `encDistFrom`, which is the distance only below 64 distance bits (finding F1). |
| `wallace_tree`, `dadda_tree`, `equal_const*`, the `#if 0` power-of-two divider, `INCLUDE_REDUNDANT_CLAUSES` | Disabled by the preprocessor in this repository. |
| `cnft` and the SAT solvers | The back end is the `PropIface` interface in `Spec/Prop.lean` (assumption A1). |

## Assumptions

* **A1 — The `propt` does what `Spec/Prop.lean` says.** Every gate returns
  a literal that equals the Boolean function of its inputs in every model
  of the new constraints, and adds constraints that every old model extends
  to; `new_variable` returns a fresh, unconstrained variable; `lcnf`,
  `l_set_to` and `set_equal` add exactly their constraint. *Which* literal a
  gate returns is not assumed, so the theorems hold for any constant
  propagation (`cnft::land` returns `b` when `a` is true, and so on).
  `Proof/Consistency.lean` gives a concrete back end satisfying all laws
  (`cnfProp`), so the laws are consistent and no theorem is vacuous.
* **A2 — `propt::new_variables` is the base-class loop** (`prop.cpp`). It
  is virtual; an override that returned anything but fresh variables would
  break `unsigned_divider` and the compact `lt_or_le`.
* **A3 — `integer2binary(n, w)` yields the `w` low bits of `n` in two's
  complement, and `binary2integer(s, false)` the unsigned value of `s`**
  (`src/util/mp_arith.cpp`). Used by `build_constant`, `from_constant`.
* **A4 — Preconditions.** Operands have equal widths where the C++ says
  so, and the comparisons and dividers have at least one bit (`lt_or_le`'s
  `PRECONDITION(!bv0.empty())`). Inputs mention only allocated variables.
* **A5 — `has_set_to()` and `cnf_handled_well()` are fixed for the life of
  a `propt`.** Every `propt` in this repository returns `true` for both;
  hw-cbmc's `aig_prop_baset` returns `false` for both and
  `aig_prop_constraintt` has `has_set_to()` only. The model keeps both as
  parameters, so both encodings are proved where both exist.

Division by zero: `unsigned_divider` leaves quotient and remainder
unconstrained when the divisor is zero (`bv_utils.cpp:1309-1313`), and
`DivRel` says exactly that. Each call allocates its own variables, so
`a / b` and `a % b` with `b = 0` are unrelated.

## Layout

```
Flattening/Spec/     what a literal, a value and a correct encoding are; the propt interface
Flattening/Impl/     the model of bv_utils.cpp, each module headed by the code it models
Flattening/Proof/    the theorems, and the concrete propt (Consistency.lean)
Axioms.lean          axiom audit: no `sorryAx` anywhere
check-drift.sh       per-function freshness check against the audited commit
check-citations.sh   prints every line citation with the line it points at
AUDIT.md             the code-to-model mapping, and the findings
```

The only proof obligation that could not leave `Impl/` is the termination
measure of `unsignedMultiplier` (`mulMeasure_dec`).

## The theorems to read first

```lean
-- Proof/Compare.lean: lt_or_le, every representation and both encodings
theorem ltOrLe_enc (orEqual : Bool) (rep : Rep) (hl : a.length = b.length) (hne : a ≠ []) … :
    Encodes P s (ltOrLe P orEqual a b rep s) (fun _ => True)
      (fun σ o => o.eval σ = cmpSpec orEqual rep σ a b)

-- Proof/Multiplier.lean: the product modulo 2^n
theorem unsignedMultiplier_enc : ∀ m a b s, mulMeasure a b = m → a.length = b.length → … →
    Encodes P s (unsignedMultiplier P a b s) (fun _ => True) (fun σ r => MulRel σ a b r)

-- Proof/Divider.lean: C's truncating division, modulo 2^n
theorem signedDivider_enc (hl : a.length = b.length) … :
    Encodes P s (signedDivider P a b s) (fun _ => True) (fun σ r => SDivRel σ a b r)

-- Proof/SignedOverflow.lean: the signed overflow literal is exactly "out of range"
theorem overflowSub_signed_enc (hne : a ≠ []) (hl : a.length = b.length) … :
    Encodes P s (overflowSub P a b .signed s) (fun _ => True)
      (fun σ o => o.eval σ = true ↔
        ¬(-(2 : Int) ^ (a.length - 1) ≤ toInt σ a - toInt σ b ∧
          toInt σ a - toInt σ b < (2 : Int) ^ (a.length - 1)))

-- Proof/Saturate.lean: saturating_add_sub clamps the exact result
theorem saturatingAddSub_signed_enc … :
    Encodes P s (saturatingAddSub P a b subtract .signed s) (fun _ => True)
      (fun σ r => r.length = a.length ∧
        toInt σ r = clamp ((2 : Int) ^ (a.length - 1))
          (toInt σ a + (if subtract then -toInt σ b else toInt σ b)))

-- Proof/Shift.lean: the barrel shifter shifts by encDist, which is the
-- distance only below 64 distance bits
theorem shiftBv_enc … : Encodes P s (shiftBv P op k dist s) (fun _ => True)
    (fun σ out => out.length = op.length ∧
      toNat σ out = shiftVal k op.length (toNat σ op) (encDistFrom σ dist 0))
theorem stageDistance_wraps (j : Nat) (h : sizeTBits ≤ j) : stageDistance j = 0
```
