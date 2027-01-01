union U
{
  unsigned u;
  float f;
};

int main()
{
  union U a, b;
  a.u = 0xbf800000u; // -1.0f
  b.u = 0xc0000000u; // -2.0f
  int r1 = a.f < b.f;
  __CPROVER_assert(r1 == 0, "float < on negative values");

  float z = 0.0f;
  float nz = -z;
  int r2 = z == nz;
  __CPROVER_assert(r2 == 1, "float == on zeros of different sign");
  return 0;
}
