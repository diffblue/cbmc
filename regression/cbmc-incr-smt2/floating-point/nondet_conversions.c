double nondet_double(void);
float nondet_float(void);
int nondet_int(void);

int main()
{
  double d = nondet_double();
  __CPROVER_assume(d == d);
  float narrowed = (float)d;
  __CPROVER_assert(narrowed != 1.0f, "narrowed can be one");
  __CPROVER_assert(narrowed == narrowed, "narrowing keeps non-NaN");

  float f = nondet_float();
  double widened = (double)f;
  __CPROVER_assert((float)widened == f || f != f, "widening is exact");

  int i = nondet_int();
  float from_int = (float)i;
  __CPROVER_assert(from_int != 3.0f, "int to float can be three");

  __CPROVER_assume(f > -100.0f && f < 100.0f);
  int to_int = (int)f;
  __CPROVER_assert(to_int > -100 && to_int < 100, "float to int range");
  __CPROVER_assert(to_int != 42, "float to int can be 42");
  return 0;
}
