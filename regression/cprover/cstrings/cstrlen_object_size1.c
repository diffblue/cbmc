int main()
{
  char buffer[64];
  buffer[63] = 0;
  __CPROVER_assert(__CPROVER_is_cstring(buffer), "property 1");   // passes
  __CPROVER_assert(__CPROVER_cstrlen(buffer) < 64, "property 2"); // passes
  return 0;
}
