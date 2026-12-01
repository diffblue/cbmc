using cr = const int &;
using rr = int &&;

struct F
{
  int k = 0;
  // viable only for a callable T; T{} with T deduced as `F &' is a
  // substitution failure, with T `const F &' a call of a temporary F
  template <typename T, typename = decltype(T{}(0))>
  F &operator=(T &&)
  {
    k = 99;
    return *this;
  }
  F &operator=(const F &other)
  {
    k = other.k;
    return *this;
  }
};

int main()
{
  // N5008 [dcl.init.list]/3.10: a value-initialized temporary that the
  // reference is bound to
  int x = cr{} + rr{};
  __CPROVER_assert(x == 0, "value-initialized temporaries");
  F a, b;
  b.k = 1;
  const F &cb = b;
  a = cb;
  __CPROVER_assert(a.k == 1, "copy assignment");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
