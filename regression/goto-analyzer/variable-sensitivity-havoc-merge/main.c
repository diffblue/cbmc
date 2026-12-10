void opaque(int *);
int nondet(void);

int main()
{
  int m = 0;
  if(nondet())
    goto done;
  // a call of a function without a body havocs the environment
  opaque(&m);
done:
  __CPROVER_assert(m == 0, "conditional call"); // may fail
  return 0;
}
