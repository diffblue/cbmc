int main(void)
{
  // Constant propagation turns the size of z into (signed long int)3u, cast
  // to size_t, which --no-simplify does not simplify.
  unsigned three = 3;
  int z[three];

  unsigned k;
  __CPROVER_assume(k < 3);

  // reading bytes of z lowers byte operators in the decision procedure
  z[k] = 0x01010101;
  char *p = (char *)z;
  __CPROVER_assert(p[4 * k + 1] == 1, "byte of z[k]");

  // copying z to an array of a different type does the same
  int x[3];
  __CPROVER_array_copy(x, z);
  __CPROVER_assert(x[k] == z[k], "copied element");

  return 0;
}
