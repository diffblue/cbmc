// Bits that pass through a float member of a union.
union U
{
  float f;
  unsigned u;
};

union W
{
  unsigned u;
  float f;
};

int main(void)
{
  unsigned x;
  union U a;
  a.u = x;
  union W b = {.f = a.f};
  __CPROVER_assert(b.u == x, "bits survive a float member");
  return 0;
}
