int main(void)
{
  _Complex __CPROVER_bitvector[16] a = 7;
  _Complex unsigned __CPROVER_bitvector[16] u = 1;
  _Complex __CPROVER_floatbv[32][23] f = 1.5;
  _Complex __CPROVER_fixedbv[32][16] x = 1;
  // a conversion to a real type yields the real part
  __CPROVER_assert(
    sizeof(a) == 4 && (__CPROVER_bitvector[16])(a / 2) == 3, "bitvector");
  __CPROVER_assert(
    sizeof(u) == 4 && (unsigned __CPROVER_bitvector[16])(u - 2) == 65535,
    "unsigned bitvector");
  __CPROVER_assert(sizeof(f) == 8 && (float)(f / 2) == 0.75f, "floatbv");
  __CPROVER_assert(
    sizeof(x) == 8 && (__CPROVER_fixedbv[32][16])x == 1, "fixedbv");
  return 0;
}
