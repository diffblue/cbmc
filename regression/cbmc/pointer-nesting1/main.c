// A type nested 64 deep: CBMC's search for the symbols of a type visited a
// type's only subtype twice, so its cost doubled per level of nesting.
int ****************************************************************p;

int main(void)
{
  __CPROVER_assert(p == 0, "a global pointer is initially null");
  return 0;
}
