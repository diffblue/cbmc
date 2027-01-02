int main()
{
  int i;
  char *c = (char *)&i;

  // Reads of the same address with different widths: the lowest byte being 5
  // does not imply that the whole int is 5.
  if(*c == 5)
    __CPROVER_assert(i == 5, "property 1"); // should fail

  return 0;
}
