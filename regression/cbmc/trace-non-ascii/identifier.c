int main(void)
{
  // CBMC stores the identifier with the universal character name as UTF-8
  int na\u00efve = 1;
  __CPROVER_assert(na\u00efve == 0, "fails");
  return 0;
}
