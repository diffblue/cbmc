// The address of a function template passed to a function pointer parameter of
// operator().
template <typename T>
T id_mul(T a, T b)
{
  return a * b;
}

struct F
{
  int operator()(long (*fp)(long, long)) const
  {
    return (int)fp(3, 4);
  }
};

int main()
{
  F f;
  __CPROVER_assert(f(&id_mul) == 12, "(b) operator() argument");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
