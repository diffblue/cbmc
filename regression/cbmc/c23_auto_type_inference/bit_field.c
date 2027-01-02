struct S
{
  unsigned u : 3;
  signed s : 4;
};

int main(void)
{
  struct S x = {7, -8};
  // GCC accepts a bit-field initializer for auto; CBMC gives the object the
  // declared type of the bit-field.
  auto u = x.u;
  auto s = x.s;
  __CPROVER_assert(u == 7, "u has the value of x.u");
  __CPROVER_assert(s == -8, "s has the value of x.s");
  u = -1;
  __CPROVER_assert(u > 0, "u is unsigned");
  __CPROVER_assert(sizeof(u) == sizeof(unsigned), "u is an unsigned int");
  return 0;
}
