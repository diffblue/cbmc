# Lean proof: the expression-level IEEE 754 encoding `float_bvt`

A machine-checked model of `src/solvers/floatbv/float_bv.cpp`, the
`exprt`-level twin of `float_utils.cpp`: instead of emitting literals it
builds bit-vector expressions that the SMT back end or `boolbvt` converts
later.  It is checked against the same IEEE specification as
[`../floatbv`](../floatbv) (a path dependency, which builds on
[`../flattening`](../flattening); Lean core only, builds offline).

```bash
cd lean/float_bv && lake build           # warning-free
lake env lean Axioms.lean                # axiom audit
```

## Status

Work in progress.  So far only the substrate: `FloatBv/Spec/ExprSem.lean`,
the CBMC semantics of the `exprt` operators `float_bv.cpp` uses (typecast
between integer widths, `extractbits`, `concatenation`, shifts, signed and
unsigned comparison, ...), with the conventions pinned down from
`bitvector_expr.h` and `boolbv_*.cpp`.

## Not modelled

All of `float_bv.cpp` so far.

## Assumptions

* **C1** — operators evaluate as `boolbvt` converts them; the generic
  `irept` machinery is not modelled.
* **C2** — shift distances are below `2^31` (constant) and at most 64 bits
  wide (symbolic); beyond that finding F1 of `../flattening/AUDIT.md`
  applies.
