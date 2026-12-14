/-
Module: The static functions of `bv_utilst`

These rearrange literals and never call the `propt`
(`src/solvers/flattening/bv_utils.cpp`, `bv_utils.h`):

```cpp
static bvt build_constant(const mp_integer &i, std::size_t width);
static mp_integer from_constant(const bvt &bv);
static bvt inverted(const bvt &op);
static bvt shift(const bvt &op, const shiftt shift, std::size_t distance);
static bool is_constant(const bvt &bv);
static bvt extension(const bvt &bv, std::size_t new_size, representationt rep);
static bvt zeros(std::size_t new_size);
static bvt extract(const bvt &a, std::size_t first, std::size_t last);
static bvt extract_msb(const bvt &a, std::size_t n);
static bvt extract_lsb(const bvt &a, std::size_t n);
static bvt concatenate(const bvt &a, const bvt &b);
static bvt verilog_bv_normal_bits(const bvt &);
static inline literalt sign_bit(const bvt &op) { return op.back(); }
```

`build_constant` goes through `integer2binary` (`src/util/mp_arith.cpp`),
which yields the `width` low bits of the two's-complement representation;
`from_constant` through `binary2integer(s, false)`, the unsigned value.  The
model states both directly (assumption A3).
-/

import Flattening.Impl.Prim

namespace Flattening

/-- `representationt` -/
inductive Rep where
  | signed
  | unsigned
  deriving DecidableEq, Repr

/-- `shiftt` -/
inductive ShiftKind where
  | left
  | lright
  | aright
  | rotateLeft
  | rotateRight
  deriving DecidableEq, Repr

/-- The `w` low bits of `n`, least significant first. -/
def natBits : Nat → Nat → List Bool
  | 0, _ => []
  | w + 1, n => (n % 2 == 1) :: natBits w (n / 2)

/-- `build_constant(n, width)`:
```cpp
  std::string n_str=integer2binary(n, width);
  ...
  for(std::size_t i=0; i<width; i++)
    result[i]=const_literal(n_str[width-i-1]=='1');
```
-/
def buildConstant (n : Int) (w : Nat) : Bv :=
  (natBits w (n % (2 ^ w : Nat)).toNat).map Lit.const

/-- `is_constant(bv)`: every literal is a constant. -/
def isConstant (bv : Bv) : Bool := bv.all Lit.isConst

/-- `from_constant(bv)`, the unsigned value of a constant vector:
```cpp
  for(std::size_t i = 0; i < width; i++)
    s[width - i - 1] = bv[i].is_true() ? '1' : '0';
  return binary2integer(s, false);
```
-/
def fromConstant (bv : Bv) : Nat := val (bv.map Lit.isTrue)

/-- `inverted(bv)`: `literal = !literal` for each bit. -/
def inverted (bv : Bv) : Bv := bv.map Lit.not

/-- `sign_bit(op)`, `op.back()`.  The default literal is never used: every
caller has a non-empty vector (it is undefined behaviour in the C++). -/
def signBit (bv : Bv) : Lit := bv.getLastD (Lit.const false)

/-- `extension(bv, new_size, rep)`:
```cpp
  bvt result=bv;
  result.resize(new_size);
  literalt extend_with=
    (rep==representationt::SIGNED && !bv.empty())?bv[old_size-1]:
    const_literal(false);
  for(std::size_t i=old_size; i<new_size; i++)
    result[i]=extend_with;
```
`resize` truncates when `new_size < old_size`.
-/
def extension (bv : Bv) (newSize : Nat) (rep : Rep) : Bv :=
  let ext := if rep = Rep.signed ∧ bv ≠ [] then signBit bv else Lit.const false
  bv.take newSize ++ List.replicate (newSize - bv.length) ext

/-- `extract(a, first, last)`: bits `first` to `last`, inclusive. -/
def extract (a : Bv) (first last : Nat) : Bv := (a.take (last + 1)).drop first

/-- `extract_msb(a, n)`: erase the `size - n` low bits. -/
def extractMsb (a : Bv) (n : Nat) : Bv := a.drop (a.length - n)

/-- `extract_lsb(a, n)`: `resize(n)`. -/
def extractLsb (a : Bv) (n : Nat) : Bv := a.take n

/-- `concatenate(a, b)`: `a` in the low bits. -/
def concatenate (a b : Bv) : Bv := a ++ b

/-- `verilog_bv_normal_bits(src)`: the even-indexed bits. -/
def verilogNormalBits : Bv → Bv
  | [] => []
  | [x] => [x]
  | x :: _ :: rest => x :: verilogNormalBits rest

/-- `verilog_bv_has_x_or_z`'s selection: the odd-indexed bits. -/
def verilogOddBits : Bv → Bv
  | [] => []
  | [_] => []
  | _ :: y :: rest => y :: verilogOddBits rest

/-- The bit `shift(src, s, dist)` puts at position `i`:
```cpp
    case shiftt::SHIFT_LEFT:
      l=(dist<=i?src[i-dist]:const_literal(false));
    case shiftt::SHIFT_ARIGHT:
      l = dist < src.size() - i ? src[i + dist] : sign_bit(src);
    case shiftt::SHIFT_LRIGHT:
      l=(dist<src.size()-i?src[i+dist]:const_literal(false));
    case shiftt::ROTATE_LEFT:
      l=src[(src.size()+i-(dist%src.size()))%src.size()];
    case shiftt::ROTATE_RIGHT:
      l=src[(i+(dist%src.size()))%src.size()];
```
-/
def shiftBit (src : Bv) (k : ShiftKind) (dist i : Nat) : Lit :=
  let n := src.length
  let at_ := fun j => src.getD j (Lit.const false)
  match k with
  | .left => if dist ≤ i then at_ (i - dist) else Lit.const false
  | .aright => if dist < n - i then at_ (i + dist) else signBit src
  | .lright => if dist < n - i then at_ (i + dist) else Lit.const false
  | .rotateLeft => at_ ((n + i - dist % n) % n)
  | .rotateRight => at_ ((i + dist % n) % n)

/-- `shift(src, s, dist)` with a constant distance. -/
def shiftConst (src : Bv) (k : ShiftKind) (dist : Nat) : Bv :=
  (List.range src.length).map (shiftBit src k dist)

end Flattening
