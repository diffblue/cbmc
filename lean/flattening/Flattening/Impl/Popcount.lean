/-
Module: `popcount` and `address_bits`

Models `bv_utilst::popcount` (`src/solvers/flattening/bv_utils.cpp`), the
parallel bit count `pop0` of Hacker's Delight, and `address_bits`
(`src/util/arith_tools.cpp`) that fixes the number of stages:

```cpp
std::size_t address_bits(const mp_integer &size)
{
  std::size_t result = 1;

  for(mp_integer x = 2; x < size; ++result, x *= 2) {}
  ...
  return result;
}
```

```cpp
bvt bv_utilst::popcount(const bvt &bv)
{
  PRECONDITION(!bv.empty());
  std::size_t log2 = address_bits(bv.size());
  CHECK_RETURN(log2 >= 1);
  bvt x = bv;
  for(std::size_t stage = 0; stage < log2; ++stage)
  {
    std::size_t shift_amount = 1 << stage;     // 1, 2, 4, 8, 16, ...
    std::size_t field_size = 2 * shift_amount; // 2, 4, 8, 16, 32, ...
    if(x.size() <= shift_amount)
      break;
    bvt x_shifted = shift(x, shiftt::SHIFT_LRIGHT, shift_amount);
    bvt mask;
    for(std::size_t i = 0; i < x.size(); i++)
    {
      if((i % field_size) < shift_amount)
        mask.push_back(const_literal(true));
      else
        mask.push_back(const_literal(false));
    }
    bvt masked_x, masked_shifted;
    for(std::size_t i = 0; i < x.size(); i++)
    {
      masked_x.push_back(prop.land(x[i], mask[i]));
      masked_shifted.push_back(prop.land(x_shifted[i], mask[i]));
    }
    x = add(masked_x, masked_shifted);
  }
  return x;
}
```

The result has the width of `bv` (not `log2 + 1`, as the comment in the C++
says).  `1 << stage` is a `std::size_t`; `stage < log2 <= 64` for any
vector that fits in memory, so it does not wrap.  The `for` loop of
`address_bits` runs at most `size` times, which is the fuel of the model.
-/

import Flattening.Impl.Shift

namespace Flattening

variable (P : PropIface)

/-- The loop of `address_bits`: `x` doubles and `result` counts while
`x < size`.  `size` bounds the number of iterations. -/
def addressBitsLoop (size : Nat) : Nat → Nat → Nat → Nat
  | 0, _, result => result
  | fuel + 1, x, result =>
    if x < size then addressBitsLoop size fuel (2 * x) (result + 1) else result

/-- `address_bits(size)`. -/
def addressBits (size : Nat) : Nat := addressBitsLoop size size 2 1

/-- The mask of a stage: `(i % field_size) < shift_amount` for each bit. -/
def popMask (shiftAmount n : Nat) : List Bool :=
  (List.range n).map fun i => decide (i % (2 * shiftAmount) < shiftAmount)

/-- `prop.land(x[i], mask[i])` and `prop.land(x_shifted[i], mask[i])`, bit by
bit, in this order. -/
def popMaskAnd : Bv → Bv → List Bool → P.St → (Bv × Bv) × P.St
  | x :: xs, y :: ys, m :: ms, s =>
    let a := P.land x (Lit.const m) s
    let b := P.land y (Lit.const m) a.2
    let rest := popMaskAnd xs ys ms b.2
    ((a.1 :: rest.1.1, b.1 :: rest.1.2), rest.2)
  | _, _, _, s => (([], []), s)

/-- The stages of `popcount`: `fuel` stages from stage `stage` on, with the
`break` when the vector is no wider than the shift amount. -/
def popcountStages : Nat → Nat → Bv → P.St → Bv × P.St
  | 0, _, x, s => (x, s)
  | fuel + 1, stage, x, s =>
    if x.length ≤ 2 ^ stage then (x, s)
    else
      let xShifted := shiftConst x .lright (2 ^ stage)
      let p := popMaskAnd P x xShifted (popMask (2 ^ stage) x.length) s
      let r := add P p.1.1 p.1.2 p.2
      popcountStages fuel (stage + 1) r.1 r.2

/-- `popcount(bv)`. -/
def popcount (bv : Bv) (s : P.St) : Bv × P.St :=
  popcountStages P (addressBits bv.length) 0 bv s

end Flattening
