int main()
{
  char buf[4];
  buf[1] = 'a';
  buf[2] = 'b';
  buf[3] = 'c';
  buf[0] = 0; // terminates buf, but not buf + 1
  __CPROVER_assert(__CPROVER_is_cstring(buf + 1), "property 1"); // fails
  return 0;
}
