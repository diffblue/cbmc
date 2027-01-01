// An array of infinite size has no size in the model.
int a[__CPROVER_constant_infinity_uint];

int main(void)
{
  unsigned i;
  __CPROVER_assume(i == 3 || i == 5);
  a[i] = 5;
  a[1] = 2;
  __CPROVER_assert(i != 5, "expected to fail");
  return 0;
}
