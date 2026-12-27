int main()
{
  unsigned char a[2][2] = {{10, 11}, {20, 21}};

  unsigned k = __VERIFIER_nondet_unsigned();
  __CPROVER_assume(k < 2);

  unsigned char *p = a[1];
  p[k] = 99;

  __CPROVER_assert(a[1][k] == 99, "the write is visible");
  __CPROVER_assert(a[1][1 - k] == 21 - k, "the rest of the row is unchanged");
  __CPROVER_assert(a[0][0] == 10 && a[0][1] == 11, "row 0 is unchanged");
}
