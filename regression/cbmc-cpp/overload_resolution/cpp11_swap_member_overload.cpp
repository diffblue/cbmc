// std::swap has several overloads that share the base name `swap` but differ
// in their template parameter lists: the generic swap(_Tp&,_Tp&) (one type
// parameter) and the pair swap(pair<_T1,_T2>&, ...) (two type parameters).
// std::swap(a, other.a) on two unsigned lvalues selects the generic
// overload; a declaration of a function template corresponds to the
// definition with the same template parameter list and signature
// ([temp.over.link]), so the pair overload's two-parameter list plays no
// part in instantiating it.
//
// Non-vacuous: the asserted post-swap values are only correct if swap_self's
// body is actually present and the swap really executes.
#include <utility>

struct S
{
  unsigned a;
  void swap_self(S &other)
  {
    std::swap(a, other.a);
  }
};

int main()
{
  S x, y;
  x.a = 1;
  y.a = 2;
  x.swap_self(y);
  __CPROVER_assert(x.a == 2, "member swap: x takes y's value");
  __CPROVER_assert(y.a == 1, "member swap: y takes x's value");
  return 0;
}
