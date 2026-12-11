int main()
{
  int argc;
  char **argv;
  const char *s = argc > 1 ? argv[1] : "";
  __CPROVER_assert(__CPROVER_is_cstring(s), "property 1"); // fails
  return 0;
}
