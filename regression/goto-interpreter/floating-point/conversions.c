int main()
{
  float f = 1.5f;
  int r1 = (int)f;
  __CPROVER_assert(r1 == 1, "conversion of float to int");

  int i = 3;
  float r2 = (float)i;
  __CPROVER_assert(r2 == 3.0f, "conversion of int to float");

  double r3 = f;
  __CPROVER_assert(r3 == 1.5, "conversion of float to double");
  return 0;
}
