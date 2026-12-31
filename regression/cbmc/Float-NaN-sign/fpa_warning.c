float nondet_float(void);

int main(void)
{
  float f = nondet_float();
  float r = f + 1.0f;
  // the solver needs to find f == 2
  __CPROVER_assert(r != 3.0f, "f + 1 can be 3");
  return 0;
}
