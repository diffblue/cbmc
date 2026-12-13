// As int.c, for an array of floats.
union W
{
  float a[2];
  unsigned long long u;
};

int main(void)
{
  float f;
  union W w;
  w.a[0] = f;
  w.a[1] = -f;
  __CPROVER_assert(
    f != 1.0f || w.u == 0xbf8000003f800000ull, "bits of an array");
  return 0;
}
