int main()
{
  int i;
  unsigned *u = (unsigned *)&i;

  // Reads of the same address at int and unsigned, which have the same width:
  // the cast between them keeps the bits, so the reads are still equated.
  if(i == -1)
    __CPROVER_assert(*u == 0xffffffffu, "property 1"); // should pass

  return 0;
}
