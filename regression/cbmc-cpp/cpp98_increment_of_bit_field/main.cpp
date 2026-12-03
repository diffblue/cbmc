// ++ and -- apply to bit-fields; ++x is x += 1, an lvalue.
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
  int old = s.a++;
  __CPROVER_assert(old == 1 && s.a == 2, "value of a post-increment");
  (++s.b) = 5;
  __CPROVER_assert(s.b == 5 && s.a == 2, "a pre-increment is an lvalue");
  (s.b += 1) = 2;
  __CPROVER_assert(s.b == 2 && s.a == 2, "a compound assignment is one");
  (s.b = 1) = 3;
  __CPROVER_assert(s.b == 3 && s.a == 2, "an assignment is one");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
