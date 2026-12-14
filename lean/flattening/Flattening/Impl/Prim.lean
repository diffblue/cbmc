/-
Module: Small helpers that sequence `propt` calls

`bv_utils.cpp` issues runs of `prop.lcnf(...)` calls and allocates vectors
of variables with `propt::new_variables` (`src/solvers/prop/prop.cpp`):

```cpp
bvt propt::new_variables(std::size_t width)
{
  bvt result;
  result.reserve(width);
  for(std::size_t i=0; i<width; i++)
    result.push_back(new_variable());
  return result;
}
```

`new_variables` is virtual; the model uses the base-class implementation
(assumption A2 of the README).
-/

import Flattening.Spec.Prop

namespace Flattening

variable (P : PropIface)

/-- A run of `prop.lcnf(c)` calls, in order. -/
def lcnfs : List (List Lit) → P.St → P.St
  | [], s => s
  | c :: cs, s => lcnfs cs (P.lcnf c s)

/-- `propt::new_variables(width)`. -/
def newVariables : Nat → P.St → Bv × P.St
  | 0, s => ([], s)
  | k + 1, s =>
    let r := P.newVariable s
    let rs := newVariables k r.2
    (r.1 :: rs.1, rs.2)

/-- A `bvt` of `n` copies of `const_literal(false)`: `bv_utilst::zeros`. -/
def zeros (n : Nat) : Bv := List.replicate n (Lit.const false)

end Flattening
