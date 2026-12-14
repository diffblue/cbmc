# Audit: `src/solvers/flattening/bv_utils.cpp` ↔ `lean/flattening`

Every line number below is this file's own last commit: a change to an
audited function is expected to update its citations here in the same commit.
[`check-drift.sh`](check-drift.sh) reports audited functions that have changed
since, by taking the audited commit to be the one that last touched this file.
Non-empty output means the citations below need re-reading; it does not mean a
theorem is wrong. [`check-citations.sh`](check-citations.sh) prints each
citation with the line it points at.

This is technique (A) of
[`LEAN-FOR-EBMC.md`](https://github.com/diffblue/hw-cbmc/blob/main/doc/LEAN-FOR-EBMC.md):
the algorithm is written in Lean and proved, and the C++ is audited against it
by eye. The mapping is the weak link; the table is what makes it checkable.

---

## 1. Findings

Four defects, in order of how much they matter. F1 gives wrong answers on
valid input today; F2 is latent; F3 and F4 are in code with no effect on
answers. None is fixed here.

### F1 — Shifts by large distances are wrong, and the constant and symbolic paths disagree

The barrel shifter doubles a `std::size_t` once per distance bit:

```cpp
// bv_utils.cpp:563-578
  std::size_t d=1, width=op.size();
  ...
  for(std::size_t stage=0; stage<dist.size(); stage++)
  {
    if(dist[stage]!=const_literal(false))
    {
      bvt tmp=shift(result, s, d);
  ...
    d=d<<1;
```

After 64 stages `d` has wrapped to `0`, so distance bit 64 and above shift by
`0`. The model keeps the wrap (`stageDistance`, `Impl/Shift.lean`), and
`shiftBv_enc` proves that the shifter shifts by
`encDistFrom σ dist 0 = Σⱼ bitⱼ · (2^j mod 2^64)`; `encDist_eq_toNat` shows
that is the distance only when the distance has at most 64 bits, and
`stageDistance_wraps` that every later stage shifts by `0`.

The constant path in `boolbvt::convert_shift` has a second, different cut-off:

```cpp
// boolbv_shift.cpp:60
    if(i<0 || i>std::numeric_limits<signed>::max())
      distance=0;
```

so a constant distance above `INT_MAX` shifts by `0`, while the same value as a
symbolic distance below `2^64` shifts all bits out. Both are reachable from the
SMT-LIB front end, whose `bvshl`/`bvlshr` shift everything out for any
distance at or beyond the width:

```smt2
; symbolic distance 2^64 on 128 bits: smt2_solver says sat, z3 says unsat
(declare-const x (_ BitVec 128))
(declare-const n (_ BitVec 128))
(assert (= x #x00000000000000000000000000000005))
(assert (bvuge n #x00000000000000010000000000000000))
(assert (bvule n #x00000000000000010000000000000000))
(assert (not (= (bvlshr x n) #x00000000000000000000000000000000)))
(check-sat)

; constant distance 2^31 on 64 bits: smt2_solver says sat, z3 says unsat
(declare-const x (_ BitVec 64))
(assert (not (= (bvshl x #x0000000080000000) #x0000000000000000)))
(check-sat)
```

From C the defect is masked by `--undefined-shift-check`, on by default; with
`--no-undefined-shift-check`, `x >> n` for an `unsigned __int128 n == 2^64`
evaluates to `x`. A fix would saturate `d` at `width` for the shifts, keep it
modulo `width` for the rotations, and make the constant path agree. The
rotations and the arithmetic `>>` have the same wrap (`shiftBv_rotl_enc`,
`shiftBv_rotr_enc` and `shiftBv_aright_enc` are stated for `encDistFrom`);
a rotation by a distance of 65 or more bits rotates by the sum of
`2^j mod 2^64`, not of `2^j`, and so by the wrong amount whenever `n` does not
divide `2^64`. No reproducer is given for the rotations: this was not tried
on any front end.

### F2 — `cond_implies_equal` constrains nothing on a non-CNF back end (latent)

```cpp
// bv_utils.cpp:1782-1799
  if(prop.cnf_handled_well())
  {
    ... two clauses per bit ...
  }
  else
  {
    prop.limplies(cond, equal(a, b));
  }
```

The `else` branch builds `cond => a == b` and discards the literal, so no model
is excluded. `condImpliesEqual` (`Impl/Adder.lean`) keeps that; no theorem is
stated for it. Nothing is wrong today: every `propt` in this repository has
`cnf_handled_well()`, the calls in `float_utils.cpp` are in `#if 0`,
`float_approximationt` has no user, and `bv_pointers_wide.cpp` (`cprover`)
uses a CNF back end. hw-cbmc's `aig_prop_constraintt` returns `false`, so a
future caller there would get no constraint. The intended code is
`prop.l_set_to_true(prop.limplies(cond, equal(a, b)))`.

### F3 — `signed_multiplier_no_overflow` excludes representable products (no caller)

```cpp
// bv_utils.cpp:1147-1152
  bvt neg0=cond_negate_no_overflow(op0, sign0);
  ...
  prop.l_set_to_false(sign_bit(result));
```

`cond_negate_no_overflow` asserts that a negative operand is not `INT_MIN`, and
the sign-bit constraint asserts `|a|·|b| < 2^(n-1)`. Both exclude products that
fit: `INT_MIN * 1`, and `-2^(n-2) * 2`. The function has no caller in CBMC or
hw-cbmc (`multiplier_no_overflow` is its only user, and has none). Modelled as
`signedMultiplierNoOverflow`; no theorem, because the natural one is false.

### F4 — The operand swap in `unsigned_multiplier_no_overflow` has no effect

```cpp
// bv_utils.cpp:1051-1060
  if(is_constant(_op1))
    _op0.swap(_op1);
  ...
  for(std::size_t sum=0; sum<op0.size(); sum++)
```

The loop reads `op0` and `op1`, not the swapped copies, so a constant second
operand still produces one partial product per bit of the first. This costs
formula size, not correctness: `unsignedMultiplierNoOverflow_enc` holds
either way. Its only live caller, `unsigned_divider`, passes the fresh
quotient as `op0` and the divisor as `op1`, so a constant divisor is exactly
the case the swap was meant for.

---

## 2. Mapping

`bv_utils.cpp`, as of this file's commit. "Model" names the Lean definition,
"theorem" the claim; `—` means modelled without a theorem.

| C++ | Model (`Impl/`) | Theorem (`Proof/`) |
|---|---|---|
| `build_constant`, `bv_utils.cpp:17` | `buildConstant` (`Static`) | `toNat_buildConstant_int` (`Static`) |
| `from_constant`, `bv_utils.cpp:28` | `fromConstant` (`Static`) | `toNat_const_eq_fromConstant` (`Divider`) |
| `is_one`, `bv_utils.cpp:38` | `isOne` (`Adder`) | `isOne_enc` (`Negate`) |
| `set_equal`, `bv_utils.cpp:47` | `setEqualBv` (`Adder`) | `setEqualBv_enc` (`Negate`) |
| `extract`, `extract_msb`, `extract_lsb`, `bv_utils.cpp:54`, `bv_utils.cpp:70`, `bv_utils.cpp:82` | `extract`, `extractMsb`, `extractLsb` (`Static`) | `toNat_extract`, `toNat_extractMsb`, `toNat_extractLsb` (`Static`) |
| `concatenate`, `bv_utils.cpp:92` | `concatenate` (`Static`) | `toNat_concatenate` (`Static`) |
| `select`, `bv_utils.cpp:108` | `select` (`Adder`) | `select_enc` (`Adder`) |
| `extension`, `bv_utils.cpp:121` | `extension` (`Static`) | `toNat_zeroExtension`, `toInt_signExtension` (`Static`) |
| `full_adder`, `bv_utils.cpp:155` | `fullAdder`, `constInput`, `fullAdderClauses` (`Adder`) | `fullAdder_enc` (`FullAdder`) |
| `carry`, `bv_utils.cpp:249` | `carry`, `carryClauses` (`Adder`) | `carry_enc` (`FullAdder`) |
| `adder`, `bv_utils.cpp:328` | `adder` (`Adder`) | `adder_enc` (`Adder`) |
| `carry_out`, `bv_utils.cpp:336` | `carryOut` (`Adder`) | `carryOut_enc` (`Adder`) |
| `add_sub(…, bool)`, `bv_utils.cpp:362` | `addSub` (`Adder`) | `addSub_enc` (`Adder`) |
| `add_sub(…, literalt)`, `bv_utils.cpp:376` | `addSubLit` (`Adder`) | `addSubLit_enc` (`Adder`) |
| `saturating_add_sub`, `bv_utils.cpp:388` | `saturatingAddSub`, `saturateUnsigned`, `saturateSignedLow` (`Adder`) | `saturatingAddSub_unsigned_enc`, `saturatingAddSub_signed_enc` (`Saturate`) |
| `overflow_add`, `bv_utils.cpp:461` | `overflowAdd` (`Adder`) | `overflowAdd_unsigned_enc` (`Static`), `overflowAdd_signed_enc` (`SignedOverflow`) |
| `overflow_sub`, `bv_utils.cpp:488` | `overflowSub` (`Adder`) | `overflowSub_unsigned_enc` (`Static`), `overflowSub_signed_enc` (`SignedOverflow`) |
| `adder_no_overflow`, `bv_utils.cpp:517` | `adderNoOverflow` (`Adder`) | `adderNoOverflow_unsigned_enc` (`NoOverflow`), `adderNoOverflow_signed_enc` (`SignedOverflow`) |
| `shift(…, const bvt &)`, `bv_utils.cpp:563` | `shiftBv`, `shiftStages`, `stageDistance` (`Shift`) | `shiftBv_enc`, `encDist_eq_toNat`, `stageDistance_wraps` (`Shift`); `shiftBv_aright_enc`, `shiftBv_rotl_enc`, `shiftBv_rotr_enc`, `shiftStages_rel` (`ShiftGen`) |
| `shift(…, std::size_t)`, `bv_utils.cpp:587` | `shiftConst`, `shiftBit` (`Static`) | `shiftConst_left_toNat`, `shiftConst_lright_toNat`, `shiftConst_aright` (`Shift`); `shiftConst_aright_toInt` (`ShiftGen`) |
| `negate`, `bv_utils.cpp:643` | `negate` (`Adder`) | `negate_enc` (`Negate`) |
| `negate_no_overflow`, `bv_utils.cpp:651` | `negateNoOverflow` (`Adder`) | `negateNoOverflow_enc` (`Negate`) |
| `overflow_negate`, `bv_utils.cpp:657` | `overflowNegate` (`Adder`) | `overflowNegate_enc` (`Negate`) |
| `incrementer`, `bv_utils.cpp:670` | `incrementer` (`Adder`) | `incrementer_enc` (`Negate`) |
| `inverted`, `bv_utils.cpp:693` | `inverted` (`Static`) | `toNat_inverted` (`Arith`) |
| `unsigned_multiplier`, `bv_utils.cpp:979` | `unsignedMultiplier`, `plainMultiplier`, `partialProducts`, `sumProducts` (`Multiplier`) | `unsignedMultiplier_enc`, `plainMultiplier_enc` (`Multiplier`) |
| `unsigned_multiplier_no_overflow`, `bv_utils.cpp:1043` | `unsignedMultiplierNoOverflow`, `mulNoOverflowLoop` (`Multiplier`) | `unsignedMultiplierNoOverflow_enc` (`NoOverflow`) |
| `signed_multiplier`, `bv_utils.cpp:1085` | `signedMultiplier` (`Multiplier`) | `signedMultiplier_enc` (`Multiplier`) |
| `cond_negate`, `bv_utils.cpp:1107` | `condNegate` (`Adder`) | `condNegate_enc` (`Negate`) |
| `absolute_value`, `bv_utils.cpp:1120` | `absoluteValue` (`Adder`) | `absoluteValue_enc` (`Static`) |
| `cond_negate_no_overflow`, `bv_utils.cpp:1126` | `condNegateNoOverflow` (`Adder`) | `condNegateNoOverflow_enc` (`Negate`) |
| `signed_multiplier_no_overflow`, `bv_utils.cpp:1137` | `signedMultiplierNoOverflow` (`Multiplier`) | — (F3) |
| `multiplier`, `multiplier_no_overflow`, `bv_utils.cpp:1159`, `bv_utils.cpp:1178` | `multiplier`, `multiplierNoOverflow` (`Multiplier`) | by cases on `rep` from the above |
| `signed_divider`, `bv_utils.cpp:1197` | `signedDivider` (`Divider`) | `signedDivider_enc` (`Divider`) |
| `divider`, `bv_utils.cpp:1232` | `divider` (`Divider`) | by cases on `rep` from the two dividers |
| `unsigned_divider`, `bv_utils.cpp:1253` | `unsignedDivider`, `dividerConstraints` (`Divider`) | `unsignedDivider_enc`, `dividerConstraints_enc` (`Divider`) |
| `equal`, `bv_utils.cpp:1484` | `equal`, `equalBits` (`Adder`) | `equal_enc` (`Negate`) |
| `is_zero`, `is_not_zero`, `is_all_ones`, `is_int_min` (`bv_utils.h`) | `isZero`, `isNotZero`, `isAllOnes`, `isIntMin` (`Adder`) | `isZero_enc`, `isNotZero_enc`, `isAllOnes_enc`, `isIntMin_enc` (`Negate`) |
| `lt_or_le`, `bv_utils.cpp:1523` | `ltOrLe`, `ltUnsignedScan`, `ltUnsignedFrom`, `ltSignedCompact`, `ltCarryStrict` (`Compare`) | `ltOrLe_enc` (`Compare`) |
| `rel`, `bv_utils.cpp:1744` | `rel` (`Compare`) | `rel_enc` (`Compare`) |
| `is_constant`, `bv_utils.cpp:1766` | `isConstant` (`Static`) | used by `toNat_const_eq_fromConstant` |
| `cond_implies_equal`, `bv_utils.cpp:1782` | `condImpliesEqual` (`Adder`) | — (F2) |
| `verilog_bv_normal_bits`, `bv_utils.cpp:1820` | `verilogNormalBits` (`Static`) | — |
| `popcount`, `bv_utils.cpp:1842` | `popcount`, `popcountStages`, `popMaskAnd`, `popMask` (`Popcount`) | — (the stages are not proved) |
| `address_bits`, `src/util/arith_tools.cpp:190` | `addressBits`, `addressBitsLoop` (`Popcount`) | `addressBits_spec` (`Popcount`) |

### What the proofs of the subtle functions rely on

* **The signed sign test of `adder_no_overflow` and `overflow_add`.** With
  `a` and `t` of the same sign, `a + t + c` overflows iff the sign of the
  wrapped sum differs from theirs; with different signs it never does
  (`signed_add_arith`, a case analysis over the sign bits and the carry).
  The subtraction is `a + ~b + 1`, and the test looks at the sign of `~b`,
  the opposite of the sign of `b`: for `b = INT_MIN`, `~b` is `INT_MAX` and
  `a + INT_MAX + 1` overflows iff `a >= 0`, which is `a - INT_MIN >= 2^(n-1)`.
  `adderNoOverflow_signed_enc` therefore needs no special case for
  `INT_MIN`, while `overflow_sub` negates `b` first, which is wrong for
  `INT_MIN` and is why it special-cases it (`overflowSub_signed_enc`:
  `a - INT_MIN` overflows iff `a >= 0`).
* **`saturating_add_sub`'s two overflow literals.** `overflow_to_max_int`
  and `overflow_to_min_int` are the two directions of the same sign test
  (`signed_sat_arith`); they are exclusive, so `(to_max || x) && !to_min`
  is all ones, all zeros or `x`. Unsigned, the carry-out of the subtraction
  `a + ~b + 1` is `a >= b`, so `sum & carry` is `max(a - b, 0)`.
* **The rotations.** `ROTATE_LEFT` reads bit `(n + i - d % n) % n`, and the
  stages compose because `d % n` is added modulo `n` (`rotLIdx_comp`); the
  64-stage wrap of F1 means a distance bit at position 64 or more
  contributes `0` instead of `2^j mod n`.

* **`full_adder`'s by-value carry** (`bv_utils.cpp:328`): `adder` passes
  `carry_out` both as `carry_in` (by value) and as `carry_out` (by
  reference). The fourteen clauses read the by-value copy, so the aliasing is
  harmless; `fullAdder` takes the old carry as an argument.
* **`lt_or_le`'s compare-below chain.** The compact encodings constrain the
  compare-below variables in one direction only. `chain_sound` shows the
  result is forced whenever the top compare-below bit holds, and `chain_ext`
  that consistent values exist (`Proof/Lex.lean`).
* **`firstComp`** (`bv_utils.cpp:1560`) is a reference into `compareBelow`,
  so the assignments replace `compareBelow[start]` for all later clauses.
  The replacement is sound only because `firstComp` is either the fresh
  variable or exactly the sign-equality test (`firstComp_cases`): when the
  signs differ it is false or unconstrained, so the low-bit clauses never
  contradict the sign clauses. By inspection, the `is_false()` skip at
  `bv_utils.cpp:1590` never fires: after the early returns `firstComp` is
  not the constant false, and the other entries are fresh variables. The
  model keeps the test, and `ltSignedResultLoop_eq` shows it would not
  change the models if it did fire.
* **`unsigned_multiplier`'s negated constant** (`bv_utils.cpp:993-996`):
  `negate(op0)` is computed, and its gates added, whether or not it is used.
  The model threads the state through it the same way. Termination of the
  recursion is `mulMeasure_dec`: the number of one bits of the constant
  operand strictly decreases. If the back end does not propagate constants,
  the negated vector is not constant and the trick is not taken; the
  theorem holds either way.
* **`unsigned_divider`'s fresh quotient and remainder**
  (`bv_utils.cpp:1318`): the no-overflow multiplier and adder constrain them
  unconditionally. `unsignedDivider_enc` shows every model of the inputs
  still extends: with a zero divisor, quotient and remainder zero satisfy all
  constraints.

### Deliberate differences between code and model

* `bvt` is `List Lit`; `v[i]` is `litAt v i`, with `const_literal(false)`
  for out-of-range indices, which the preconditions exclude.
* Loops are structural recursions over the list being iterated, in the same
  order and with the same `propt` calls.
* Where C++ leaves the evaluation order of nested call arguments
  unspecified (e.g. `carry`'s `lor(lor(land, land), land)`), the model picks
  left to right; no theorem depends on the order.
* `std::size_t` is `Nat`, except the doubling `d` of the barrel shifter,
  whose wrap is the subject of F1.
* `mp_integer` constants go through `integer2binary`/`binary2integer`,
  which are trusted (README, A3).
* `unsigned_divider`'s constraints after `prop.new_variables` are factored
  out as `dividerConstraints`; the calls and their order are unchanged.
* `ltOrLe`'s `carry_out` encoding before `or_equal` is factored out as
  `ltCarryStrict`; same calls, same order.

### Observations from modelling `popcount`

* The comment of `popcount` says the result width is `log2(bv.size()) + 1`,
  but the code returns `add(...)` of two vectors of `bv.size()` bits, so the
  result has the width of the input (`Impl/Popcount.lean`). The one caller,
  `boolbvt::convert_popcount` (`boolbv_popcount.cpp:19`), zero-extends the
  result to the width of the expression, which is right for either width.
* For `bv.size() == 1`, `address_bits(1) == 1` and the first stage breaks
  at once, so the result is `bv` itself. For `bv.size() >= 2` the `break` never
  fires: `2^(log2-1) < size` (`addressBits_spec`).
