int main()
{
  float f = 1.5f;
  float r1 = f + f;
  __CPROVER_assert(r1 == 3.0f, "float +");
  float r2 = f * 2.0f;
  __CPROVER_assert(r2 == 3.0f, "float *");
  float r3 = f - 0.5f;
  __CPROVER_assert(r3 == 1.0f, "float -");
  float r4 = f / 0.5f;
  __CPROVER_assert(r4 == 3.0f, "float /");
  float r5 = -f;
  __CPROVER_assert(r5 == -1.5f, "float unary -");
  return 0;
}
