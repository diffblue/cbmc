// The address of a function template passed to an overloaded function.
template <typename T>
T id_sum(T a, T b)
{
  return a + b;
}

int h(int (*fp)(int, int))
{
  return fp(5, 1);
}

int h(char (*fp)(char))
{
  return 100;
}

int main()
{
  __CPROVER_assert(h(&id_sum) == 6, "(c) overloaded callee");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
