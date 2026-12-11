int main()
{
  int c;
  char buffer[4];
  buffer[3] = 0;
  const char *p = c ? buffer : "";
  __CPROVER_assert(__CPROVER_is_cstring(p), "property 1"); // passes
  return 0;
}
