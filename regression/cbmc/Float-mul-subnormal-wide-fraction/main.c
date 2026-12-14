typedef __CPROVER_floatbv[19][15] fp_f15_e3_t; // f = 15, e = 3

int main()
{
  fp_f15_e3_t x, y;
  __CPROVER_assume(x == (fp_f15_e3_t)0x1p-17f); // smallest subnormal
  __CPROVER_assume(y == (fp_f15_e3_t)0x1p-17f);
  fp_f15_e3_t z = x * y; // 2^-34, rounds to 0
  __CPROVER_assert(z == (fp_f15_e3_t)0.0f, "product underflows to zero");
}
