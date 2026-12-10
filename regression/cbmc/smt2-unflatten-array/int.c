// The elements of an array in a union, read back as the bits of the union.
union W
{
  int a[2];
  unsigned long long u;
};

int main(void)
{
  int x, y;
  union W w;
  w.a[0] = x;
  w.a[1] = y;
  __CPROVER_assert(
    w.u == ((unsigned long long)(unsigned)y << 32 | (unsigned)x),
    "bits of an array");
  return 0;
}
