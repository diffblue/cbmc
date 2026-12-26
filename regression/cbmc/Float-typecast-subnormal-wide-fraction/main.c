typedef __CPROVER_floatbv[19][15] fp_f15_e3_t; // f = 15, e = 3
typedef __CPROVER_floatbv[43][39] fp_f39_e3_t; // f = 39, e = 3

int main()
{
  fp_f39_e3_t x;
  __CPROVER_assume(x == (fp_f39_e3_t)0x1p-41f); // smallest subnormal
  fp_f15_e3_t z = (fp_f15_e3_t)x; // 2^-41 rounds to 0 in f = 15, e = 3
  __CPROVER_assert(z == (fp_f15_e3_t)0.0f, "conversion underflows to zero");
}
