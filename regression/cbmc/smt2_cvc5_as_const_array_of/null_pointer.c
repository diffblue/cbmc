int main()
{
  void *p[4];
  __CPROVER_array_set(p, (void *)0);
  unsigned i;
  __CPROVER_assume(i < 4);
  __CPROVER_assert(p[i] != 0, "fails");
  return 0;
}
