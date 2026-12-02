// The operand of a computed goto (GNU labels as values) is evaluated with its
// side effects.
int run(const int *ops)
{
  static const void *const t[] = {&&op_inc, &&op_dbl, &&op_end};
  int acc = 0, pc = 0;
  goto *t[ops[pc++]];
op_inc:
  acc += 1;
  goto *t[ops[pc++]];
op_dbl:
  acc *= 2;
  goto *t[ops[pc++]];
op_end:
  return acc;
}
int main()
{
  const int ops[] = {0, 0, 1, 0, 2};
  __CPROVER_assert(run(ops) == 5, "threaded dispatch with pc++ in the goto");
  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
