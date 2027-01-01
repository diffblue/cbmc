float nondet_float(void);

int main(void)
{
  float x = nondet_float(), y = nondet_float();
  __CPROVER_assume(x == 2.0f && y == 4.0f);
  float a[2][2] = {{x * y, 1.0f}, {x * y, 2.0f}};
  __CPROVER_assert(a[0][0] == 8.0f, "first product");
  __CPROVER_assert(a[1][0] == 9.0f, "expected to fail");
  return 0;
}
