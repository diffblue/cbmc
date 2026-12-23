// Operator-overload resolution in three situations:
//
// 1. A free operator declared at global scope on a class declared at
//    global scope (e.g., `bool operator<(const BigInt &, const BigInt &)`
//    in `bigint.hh`) is used inside the body of an unrelated `operator<`
//    member function.  [over.match.oper]/3.2: the unqualified lookup for
//    the non-member candidates ignores member functions, and
//    [basic.lookup.argdep]/3.2, 4: the associated namespaces of a class
//    type include the namespace of which the class is a member; for a
//    globally-declared class, that namespace IS the global namespace.
//
// 2. `a % b` for `a` and `b` of class type with a free
//    `operator%(const T &, const T &)`, where T has only `operator%=`
//    (and no `operator%`) as a member, uses the free operator rather than
//    the built-in modulo.  [over.match.oper]/3.1: the SET OF MEMBER
//    CANDIDATES is the result of a qualified lookup `T1::operator@`, which
//    is empty here; the free operator is a non-member candidate.
//
// 3. For an arithmetic operand pair like `1UL << some_enum_const`, the
//    user-defined `operator<<(const BigInt &, const BigInt &)` is not a
//    candidate, although `BigInt` has implicit ctors from arithmetic
//    types.  Per [over.match.oper]/3.2 (last paragraph): if no operand has
//    class type, the non-member candidate set is restricted to operators
//    whose first or second parameter type is the enumeration operand type
//    itself.  A free operator on an unrelated class type (e.g., BigInt) is
//    NOT a candidate; the built-in operator (with an integral promotion of
//    the enum operand) IS the unique winner.
//
// All three occur in `mp_arith`-style libstdc++-using files that include
// `<wctype.h>` (where `_ISwbit(__ISwupper)` expands to
// `(int)((1UL << 0) << 24)` and `__ISwupper` is an enum constant).

struct BigInt
{
  int x;
  BigInt() : x(0)
  {
  }
  BigInt(int) : x(0)
  {
  }
  BigInt(unsigned long) : x(0)
  {
  }
  int compare(const BigInt &) const
  {
    return 0;
  }
  BigInt &operator%=(const BigInt &)
  {
    return *this;
  }
};

inline bool operator<(const BigInt &lhs, const BigInt &rhs)
{
  return lhs.compare(rhs) < 0;
}

inline BigInt operator%(const BigInt &lhs, const BigInt &rhs)
{
  return BigInt(lhs) %= rhs;
}

// 1. ADL: free operator< at global scope, used inside the body of an
// unrelated `operator<` member function.
class rationalt
{
  BigInt numerator;

public:
  rationalt() : numerator(0)
  {
  }
  bool operator<(const rationalt &n) const
  {
    return numerator < n.numerator;
  }
};

// 2. Free operator% at global scope, used between two BigInt values when
// only operator%= is a member.
BigInt mod(const BigInt &a, const BigInt &b)
{
  return a % b;
}

// 3. [over.match.oper]/3.2: 1UL << enum_const must use built-in
// shift, not the user-defined operator<<(BigInt, BigInt).
enum E
{
  Y0 = 0,
};

inline BigInt operator<<(const BigInt &, const BigInt &)
{
  return BigInt();
}

enum
{
  X = (int)((1UL << Y0) << 24),
};

int main()
{
  rationalt r1, r2;
  bool b = r1 < r2;
  BigInt a, c;
  BigInt m = a % c;
  (void)b;
  (void)m;
  return X != (1 << 24) ? 1 : 0;
}
