int main()
{
  int c;
  const char *p = c ? "ab" : "";

  if(c)
  {
    __CPROVER_assert(p[0] == 'a', "property 1"); // passes
    __CPROVER_assert(p[1] == 'b', "property 2"); // passes
    __CPROVER_assert(p[2] == 0, "property 3");   // passes
  }
  else
    __CPROVER_assert(*p == 0, "property 4"); // passes

  return 0;
}
