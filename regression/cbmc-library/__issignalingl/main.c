int __issignalingl(long double);

// a long double from its bits, for a little-endian architecture (arm64),
// where long double is binary128, or double on some operating systems
long double ld_of(unsigned long long d64, unsigned long long hi)
{
  union
  {
    long double ld;
    unsigned long long i[2];
  } u;
  u.i[0] = 0;
  u.i[1] = 0;
  if(sizeof(long double) == sizeof(double))
    u.i[0] = d64;
  else
  {
    u.i[0] = 1;
    u.i[1] = hi;
  }
  return u.ld;
}

int main()
{
  long double quiet = ld_of(0x7FF8000000000001ull, 0x7FFF800000000000ull);
  long double signalling = ld_of(0xFFF0000000000001ull, 0xFFFF000000000000ull);
  __CPROVER_assert(!__issignalingl(quiet), "a quiet NaN is not signalling");
  __CPROVER_assert(
    __issignalingl(signalling), "a signalling NaN is signalling");
  __CPROVER_assert(!__issignalingl(1.0l / 0.0l), "infinity is not signalling");
  __CPROVER_assert(!__issignalingl(1.0l), "1 is not signalling");
  return 0;
}
