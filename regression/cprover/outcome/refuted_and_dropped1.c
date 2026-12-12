int nondet_int();

int main()
{
  int a[2];

  __CPROVER_assert(0, "property 1"); // fails

  for(int i = 0; i < 2; i++)
    a[i] = nondet_int();

  __CPROVER_assert(a[0] == a[1], "property 2"); // the solver gives up

  return 0;
}
