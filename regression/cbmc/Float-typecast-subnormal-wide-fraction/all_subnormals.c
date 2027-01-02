typedef __CPROVER_floatbv[19][15] fp_f15_e3_t; // f = 15, e = 3
typedef __CPROVER_floatbv[43][39] fp_f39_e3_t; // f = 39, e = 3

int main()
{
  // every subnormal (or zero) of the wider-fraction format converts to a
  // subnormal, zero, or the smallest normal number
  const fp_f15_e3_t min_normal = (fp_f15_e3_t)0x1p-2f;
  fp_f39_e3_t w;
  __CPROVER_assume(-(fp_f39_e3_t)0x1p-2f < w && w < (fp_f39_e3_t)0x1p-2f);
  fp_f15_e3_t c = (fp_f15_e3_t)w;
  __CPROVER_assert(-min_normal <= c && c <= min_normal, "conversion");
}
