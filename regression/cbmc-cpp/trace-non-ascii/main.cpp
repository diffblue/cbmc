int main()
{
  // "caf\u00e9" in UTF-8, and a byte that is not well-formed UTF-8
  const char *utf8 = "caf\xc3\xa9";
  const char *invalid = "\xff";
  __CPROVER_assert(utf8[0] == 'x', "fails");
  return 0;
}
