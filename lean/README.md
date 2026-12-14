# Lean proofs

Machine-checked models of algorithms in `src/`, with proofs of the properties
that need unbounded reasoning — soundness for all inputs, and termination.
Each subdirectory is a self-contained Lean 4 package that builds with
`lake build` and uses Lean core only, so it needs no network access and no
Mathlib.

| Directory | Models | Proves |
|---|---|---|
| [`chc_solver`](chc_solver) | the CHC engine of `cprover`: `src/cprover/solver.cpp`, `inductiveness.cpp`, `propagate.cpp`, `counterexample_found.cpp`, `generalization.cpp` | the obligation queue and the effort loop terminate; `SUCCESS` means the property holds, `REFUTED` means it fails, and neither depends on the generalization heuristic |
| [`flattening`](flattening) | the bit-vector encodings of `src/solvers/flattening/bv_utils.cpp`: adders, comparisons, shifts, multipliers, dividers, and the no-overflow variants | for every width, each encoding computes what its name says and excludes exactly the assignments it is meant to (none, or those that overflow), for every `propt` back end and both clause encodings |
| [`floatbv`](floatbv) | the IEEE 754 encoding of `src/solvers/floatbv/float_utils.cpp`, on top of `flattening` | so far: comparison and classification are IEEE's for every format; the rounder is modelled against an IEEE rounding specification |
| [`float_bv`](float_bv) | the `exprt`-level twin of `float_utils`, `src/solvers/floatbv/float_bv.cpp`, on top of `floatbv` | so far: classification, `abs`, negation, comparison, `unpack` and float-to-integer conversion are IEEE's for every format, against the same specification as `floatbv`; the semantics of the `exprt` operators it builds (`Spec/ExprSem.lean`) |

## What a proof directory contains

* `lean-toolchain` and a lakefile, so that `lake build` works with no further
  setup, and pins the Lean version.
* `Spec/`, `Impl/` and `Proof/` module directories: what is claimed, the model
  of the C++ (each module headed by the code it models, quoted), and the
  theorems. A reviewer can check the first two without reading a proof.
* `Axioms.lean`, outside the library, printing the axiom dependencies of the
  headline theorems. Only `propext`, `Classical.choice` and `Quot.sound` are
  acceptable; anything else — in particular `sorryAx` — means the proof is
  incomplete.
* `README.md` saying what is proved, what is **not modelled**, and what is
  assumed.
* `AUDIT.md`: the mapping from the C++ to the model, with line citations, plus
  a `check-drift.sh` that reports audited functions which have changed since
  the audit was last brought up to date, and a `check-citations.sh` that prints
  every citation with the line it points at.

`.github/workflows/lean-proof.yaml` enforces the mechanical parts of that
list: a warning-free build, no `sorry`/`axiom`/`partial def`/`native_decide`,
and a clean axiom audit.

## What these proofs are and are not

There is no formal semantics of C++ in Lean, so a proof here is always of the
form "the algorithm the code *says* it implements is sound, and here is an
audited mapping from the code to that algorithm". The mapping is the weak
link, which is why it is written down function by function rather than
asserted. For the methodology — including the cheaper and complementary
techniques of trace replay and differential testing — see
[`LEAN-FOR-EBMC.md`](https://github.com/diffblue/hw-cbmc/blob/main/doc/LEAN-FOR-EBMC.md)
in hw-cbmc.
