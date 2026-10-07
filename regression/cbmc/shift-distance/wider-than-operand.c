int main()
{
  unsigned x;
  int s;
  unsigned long long d;
  __CPROVER_assume(x != 0);
  __CPROVER_assume(s < 0);

#if defined(HIGH_BITS)
  // the low 32 bits of d may be less than 32
  __CPROVER_assume(d > 0xFFFFFFFFULL);
  __CPROVER_assert((x >> d) == 0, "lshr shifts out all bits");
  __CPROVER_assert((x << d) == 0, "shl shifts out all bits");
  __CPROVER_assert((s >> d) == -1, "ashr keeps the sign only");
#elif defined(NEGATIVE)
  // A negative distance is read as its bit pattern: -2^32 is 2^64 - 2^32,
  // whose low 32 bits are 0. m is -2^32 as well; two assumptions keep symex
  // from propagating it as a constant.
  long long m;
  __CPROVER_assume(m >= -4294967296LL);
  __CPROVER_assume(m <= -4294967296LL);
  __CPROVER_assert((x >> -4294967296LL) == 0, "lshr by -2^32");
  __CPROVER_assert((x >> m) == 0, "lshr by a symbolic -2^32");
  __CPROVER_assert((x << -4294967296LL) == 0, "shl by -2^32");
  __CPROVER_assert((x << m) == 0, "shl by a symbolic -2^32");
  __CPROVER_assert((s >> -4294967296LL) == -1, "ashr by -2^32");
  __CPROVER_assert((s >> m) == -1, "ashr by a symbolic -2^32");
#else
  if(d < 32)
  {
    __CPROVER_assert((x >> d) == (x >> (unsigned)d), "lshr in range");
    __CPROVER_assert((x << d) == (x << (unsigned)d), "shl in range");
    __CPROVER_assert((s >> d) == (s >> (unsigned)d), "ashr in range");
  }
  else if(d <= 0xFFFFFFFFULL)
  {
    __CPROVER_assert((x >> d) == 0, "lshr, 32 <= d < 2^32");
    __CPROVER_assert((x << d) == 0, "shl, 32 <= d < 2^32");
    __CPROVER_assert((s >> d) == -1, "ashr, 32 <= d < 2^32");
  }
#endif

  return 0;
}
