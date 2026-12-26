// 500 assumptions, each followed by an assertion that it implies. Conjoining
// all earlier assumptions afresh for each assertion would take more than
// 125,000 clauses.
_Bool nondet_bool(void);

int main(void)
{
  for(int i = 0; i < 500; ++i)
  {
    _Bool b = nondet_bool();
    __CPROVER_assume(b);
    __CPROVER_assert(b, "implied by the assumption before it");
  }
  return 0;
}
