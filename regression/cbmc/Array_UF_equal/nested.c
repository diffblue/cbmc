int a[2][2000];
int b[2][2000];
int nondet_int();

int main()
{
  a[0][5] = nondet_int();
  b[0][5] = nondet_int();
  __CPROVER_assume(__CPROVER_equal(a, b));
  __CPROVER_assert(a[0][5] == b[0][5], "elements of equal arrays");

  return 0;
}
