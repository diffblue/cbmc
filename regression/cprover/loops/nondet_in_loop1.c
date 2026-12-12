int nondet_int();

int main()
{
  int a[2];

  // two distinct nondeterministic choices, at the same program location
  for(int i = 0; i < 2; i++)
    a[i] = nondet_int();

  __CPROVER_assert(a[0] == a[1], "property 1"); // should fail

  return 0;
}
