typedef __CPROVER_floatbv[19][15] fp_f15_e3_t; // f = 15, e = 3

int main()
{
  // every product of two subnormals (or zeros) is subnormal or zero
  const fp_f15_e3_t min_normal = (fp_f15_e3_t)0x1p-2f;
  fp_f15_e3_t x, y;
  __CPROVER_assume(-min_normal < x && x < min_normal);
  __CPROVER_assume(-min_normal < y && y < min_normal);
  fp_f15_e3_t z = x * y;
  __CPROVER_assert(-min_normal < z && z < min_normal, "product is subnormal");
}
