/-
Module: The barrel shifter

Models `bv_utilst::shift(const bvt &op, const shiftt s, const bvt &dist)`
(`src/solvers/flattening/bv_utils.cpp`):

```cpp
bvt bv_utilst::shift(const bvt &op, const shiftt s, const bvt &dist)
{
  std::size_t d=1, width=op.size();
  bvt result=op;

  for(std::size_t stage=0; stage<dist.size(); stage++)
  {
    if(dist[stage]!=const_literal(false))
    {
      bvt tmp=shift(result, s, d);

      for(std::size_t i=0; i<width; i++)
        result[i]=prop.lselect(dist[stage], tmp[i], result[i]);
    }

    d=d<<1;
  }

  return result;
}
```

`d` is a `std::size_t`: after 64 stages `d << 1` wraps to `0`, and every
later stage shifts by `0`.  The model keeps that (`stageDistance`); see
finding F1 in `AUDIT.md`.
-/

import Flattening.Impl.Adder

namespace Flattening

variable (P : PropIface)

/-- The number of bits of `std::size_t` on the platforms CBMC is built
for. -/
def sizeTBits : Nat := 64

/-- The value of `d` at stage `j`: `1 << j` in `std::size_t`. -/
def stageDistance (j : Nat) : Nat := 2 ^ j % 2 ^ sizeTBits

/-- The stages from `stage` on. -/
def shiftStages (k : ShiftKind) : List Lit → Nat → Bv → P.St → Bv × P.St
  | [], _, r, s => (r, s)
  | l :: ls, j, r, s =>
    if l ≠ Lit.const false then
      let r' := select P l (shiftConst r k (stageDistance j)) r s
      shiftStages k ls (j + 1) r'.1 r'.2
    else shiftStages k ls (j + 1) r s

/-- `shift(op, s, dist)` with a vector of literals as distance. -/
def shiftBv (op : Bv) (k : ShiftKind) (dist : Bv) (s : P.St) : Bv × P.St :=
  shiftStages P k dist 0 op s

end Flattening
