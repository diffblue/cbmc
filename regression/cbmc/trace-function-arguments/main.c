int global[2];

void callee(int *p, int *q, unsigned char c, _Bool b)
{
}

int main()
{
  unsigned char c;
  _Bool b;

  // None of these arguments is a constant expression: each one gets a symbol
  // that only the trace reads.
  for(int i = 0; i < 100; ++i)
    callee(&global[1], &global[c % 2], c, b);

  __CPROVER_output("c", c);

  __CPROVER_assert(!(c == 42 && b), "fails only for c == 42 and b");
}
