int nondet_int();

int main()
{
  if(nondet_int())
  {
    int a[2];

    for(int i = 0; i < 2; i++)
      a[i] = nondet_int();

    __CPROVER_assert(a[0] == a[1], "property 1"); // the solver gives up
  }
  else
  {
    __CPROVER_assert(0, "property 2"); // fails
  }

  return 0;
}
