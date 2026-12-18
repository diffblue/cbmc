int main()
{
  char buf[4];
  buf[3] = 0; // terminates buf + 1
  __CPROVER_assert(__CPROVER_is_cstring(buf + 1), "property 1"); // passes
  buf[1] = 0; // terminates buf + 1 at its first character
  __CPROVER_assert(__CPROVER_is_cstring(buf + 1), "property 2"); // passes
  __CPROVER_assert(__CPROVER_is_cstring(buf), "property 3");     // passes
  return 0;
}
