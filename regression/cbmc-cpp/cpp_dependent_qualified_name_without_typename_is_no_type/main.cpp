// N5008 [temp.res.general]/5, Example 6
template <class T>
int f(int i)
{
  // an expression, not the declaration of a variable i
  T::x *i;
  return T::x * i;
}

// the type-id of a C-style cast is no type-only context either
template <class T>
int g(int i)
{
  return (T::x)-i;
}

struct Bar
{
  static int const x = 5;
};

int main()
{
  __CPROVER_assert(f<Bar>(2) == 10, "product");
  __CPROVER_assert(g<Bar>(2) == 3, "difference");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
