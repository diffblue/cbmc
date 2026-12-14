int nondet_int();

int main()
{
  int a[2];

  // two distinct nondeterministic choices, at two program locations
  a[0] = nondet_int();
  a[1] = nondet_int();

  __CPROVER_assert(a[0] == a[1], "property 1"); // should fail

  return 0;
}
