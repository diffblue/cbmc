int a[__CPROVER_constant_infinity_uint];
int b[__CPROVER_constant_infinity_uint];
extern int c[];
extern int d[];
int main()
{
  __CPROVER_havoc_object(a);
  __CPROVER_array_copy(b, a);
  __CPROVER_assert(__CPROVER_array_equal(a, b), "a and b are equal");
  __CPROVER_array_copy(d, c);
  __CPROVER_assert(__CPROVER_array_equal(c, d), "c and d are equal");
  return 0;
}
