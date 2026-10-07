int main()
{
  unsigned x;
  int s;
  __CPROVER_assume(x != 0);
  __CPROVER_assume(s < 0);
  __CPROVER_assert((x >> 4294967296ULL) == 0, "lshr by 2^32");
  __CPROVER_assert((x << 4294967296ULL) == 0, "shl by 2^32");
  __CPROVER_assert((s >> 4294967296ULL) == -1, "ashr by 2^32");
  __CPROVER_assert((x << 4294967297ULL) == 0, "shl by 2^32 + 1");
  __CPROVER_assert((x << 3ULL) == x * 8, "shl by 3ULL");
  return 0;
}
