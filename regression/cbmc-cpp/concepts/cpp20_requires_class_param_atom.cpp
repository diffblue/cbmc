// N5008 [temp.constr.decl]/1 + [temp.deduct.general]/5: after deduction, a
// function template candidate whose associated constraints are not
// satisfied is removed from the overload set.  Here the constrained
// converting constructor deduces U2 = int for the argument 0, and
// __is_constructible(nodet*, int) is FALSE (an int prvalue is not a
// null pointer constant, [conv.ptr]/1), so the constrained candidate
// must be removed and pr(const T2&) selected -- for which the literal 0
// IS a null pointer constant.
//
// The requires-clause's atom references the ENCLOSING CLASS's template
// parameter (T2) as well as the member template's own parameter (U2):
// the associated constraints of the member include both ([temp.inst]/17).
// libstdc++ C++20 pair's requires(_S_constructible<_U1, _U2>()) expands to
// exactly such atoms (cpp20_pair_converting_ctor, cpp20_map_basic).
//
// g++ and clang++ compile and run this cleanly.
extern "C" void __CPROVER_assert(bool, const char *);

struct nodet
{
  int v;
};

template <class T2>
struct pr
{
  T2 second;
  pr(const T2 &b) : second(b)
  {
  }
  template <class U2 = T2>
    requires(__is_constructible(T2, U2))
  pr(U2 &&b) : second(static_cast<U2 &&>(b))
  {
  }
};

int main()
{
  pr<nodet *> b(0);
  __CPROVER_assert(b.second == nullptr, "null pointer constant selected");
  return 0;
}
