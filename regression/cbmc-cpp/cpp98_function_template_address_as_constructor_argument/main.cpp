// The address of a function template passed to a function pointer parameter of
// a constructor.
template <typename T>
T id_sum(T a, T b)
{
  return a + b;
}

struct S
{
  int r;
  S(int (*fp)(int, int), int x) : r(fp(x, 2))
  {
  }
};

int main()
{
  S s(&id_sum, 1);
  __CPROVER_assert(s.r == 3, "(a) constructor argument");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
