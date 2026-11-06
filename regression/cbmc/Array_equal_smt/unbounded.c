int a[__CPROVER_constant_infinity_uint];
int b[__CPROVER_constant_infinity_uint];
extern int c[];
extern int d[];
int main()
{
  __CPROVER_havoc_object(a);
  __CPROVER_havoc_object(b);
  __CPROVER_assume(a[0] == b[0]);
  __CPROVER_assert(__CPROVER_array_equal(a, b), "a and b may differ");
  __CPROVER_array_copy(b, a);
  __CPROVER_assert(__CPROVER_array_equal(a, b), "a and b are equal");
  __CPROVER_assert(__CPROVER_array_equal(c, d), "c and d may differ");
  return 0;
}
