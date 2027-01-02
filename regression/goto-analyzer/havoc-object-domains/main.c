int main()
{
  int k = 0;
  int *p = &k;
  int unaddressed = 0;
  __CPROVER_havoc_object(p);
  __CPROVER_assert(k <= 0, "pointee");                         // may change
  __CPROVER_assert(unaddressed <= 0, "local without address"); // unchanged

  // as in the approximation of inline assembly, which skips null pointers
  int j = 0;
  int *q = &j;
  if(q == 0)
    goto skip;
  __CPROVER_havoc_object(q);
skip:
  __CPROVER_assert(j <= 0, "conditional pointee"); // may change

  return 0;
}
