// Found by CSmith (random seed 1692379469), reduced with C-Reduce. The
// simplifier turns the static initialiser of b into a value of the pointer
// member. Reading the bit-fields from that value must give the values they
// were initialised with on every back-end and with either endianness.
union
{
  unsigned five : 5;
  char *a;
  unsigned one : 1;
} b = {8};

union
{
  unsigned five : 5;
  char *a;
  unsigned one : 1;
} c = {9};

int main()
{
  __CPROVER_assert(b.five == 8, "b.five");
  __CPROVER_assert(b.one == 0, "b.one");
  __CPROVER_assert(c.five == 9, "c.five");
  // one shares the bit at the lowest address with five: the least significant
  // bit of five on little-endian targets, the most significant one on
  // big-endian targets
#ifdef BIG_ENDIAN_TARGET
  __CPROVER_assert(c.one == 0, "c.one");
#else
  __CPROVER_assert(c.one == 1, "c.one");
#endif
}
