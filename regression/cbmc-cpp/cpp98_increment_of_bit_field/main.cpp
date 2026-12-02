// ++ and -- apply to bit-fields.
struct S
{
  int a : 3;
  unsigned b : 3;
};

int main()
{
  S s{};
  ++s.a;
  __CPROVER_assert(s.a == 1, "pre-increment of a bit-field");
  s.b--;
  __CPROVER_assert(s.b == 7, "post-decrement of an unsigned bit-field");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
