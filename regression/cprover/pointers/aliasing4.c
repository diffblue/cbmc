int main()
{
  _Bool b;
  unsigned char *c = (unsigned char *)&b;

  // The cast to _Bool is a value conversion ((_Bool)2 == 1), not a bitwise
  // reinterpretation, so the two reads must not be equated. cprover reads b as
  // its byte, so b is 2 here.
  if(*c == 2)
    __CPROVER_assert(b == 1, "property 1"); // should fail

  return 0;
}
