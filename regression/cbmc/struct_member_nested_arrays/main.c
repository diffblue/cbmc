struct S
{
  int val[2][3];
  int x;
};

struct S nondet_S(void);

int main(void)
{
  struct S s = nondet_S();
  struct S t = s;
  t.val[1][2] = 5;
  __CPROVER_assert(t.val[1][2] == 5, "updated element");
  __CPROVER_assert(
    t.val[0][2] == s.val[0][2] && t.val[1][1] == s.val[1][1],
    "other elements unchanged");
  __CPROVER_assert(t.val[0][0] == 0, "nondeterministic element");
  return 0;
}
