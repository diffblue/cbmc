int main()
{
  // symex propagates the constants, and the simplifier folds the shifts
  int s = -5;
  int t = 5;
  __CPROVER_assert((s >> 0x100000000ULL) == -1, "ashr of -5 by 2^32");
  __CPROVER_assert((s >> 0x8000000000000000ULL) == -1, "ashr of -5 by 2^63");
  __CPROVER_assert((t >> 0x8000000000000000ULL) == 0, "ashr of 5 by 2^63");
  return 0;
}
