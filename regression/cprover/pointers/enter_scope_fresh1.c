char *g;

int main()
{
  const char *input;
  __CPROVER_assume(__CPROVER_is_cstring(input));
  char data[4];
  g = data; // a pointer that is created after the declaration

  unsigned n;
  for(unsigned i = 0; i < n; i++)
  {
  }

  // pointers created after the declaration may point to data ...
  __CPROVER_assert(__CPROVER_r_ok(g, 4), "property 1");
  __CPROVER_assert(__CPROVER_r_ok(g, 5), "property 2"); // out of bounds

  // ... but a pointer that was valid before cannot
  __CPROVER_assert(g != input, "property 3");
  return 0;
}
