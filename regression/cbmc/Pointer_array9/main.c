int main()
{
  unsigned char a[2][2] = {{10, 11}, {20, 21}};
  unsigned char b[2][2][2] = {{{0, 1}, {2, 3}}, {{4, 5}, {6, 7}}};

  unsigned k = __VERIFIER_nondet_unsigned();
  __CPROVER_assume(k < 2);

  unsigned char *p = a[1];
  __CPROVER_assert(p[k] == 20 + k, "row of a two-dimensional array");

  unsigned l = __VERIFIER_nondet_unsigned();
  __CPROVER_assume(l == 2 || l == 3);
  __CPROVER_assert(p[l - 2] == 18 + l, "constant offsets that cancel out");

  unsigned char *q = b[1][0];
  __CPROVER_assert(q[k] == 4 + k, "row of a three-dimensional array");
}
