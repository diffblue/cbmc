// Two evaluations of the same operation on the same operand values: on
// WebAssembly (--arch emscripten), each may give a different NaN, as the
// payload and the sign of a NaN result with a non-canonical NaN operand are
// nondeterministic.
unsigned int nondet_unsigned_int(void);

int main(void)
{
  union
  {
    unsigned int i;
    float f;
  } uqn;
  uqn.i = nondet_unsigned_int();
  __CPROVER_assume(uqn.i == 0xFFC00001u);
  float qn = uqn.f, one = 1.0f;

  union
  {
    float f;
    unsigned int i;
  } a, b;
  a.f = qn + one;
  b.f = qn + one;
  __CPROVER_assert(a.i == b.i, "same NaN");
  return 0;
}
