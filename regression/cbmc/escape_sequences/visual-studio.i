int main(void)
{
  // Visual Studio's C compiler has no delimited escape sequences: \o and \N
  // are unknown escape sequences, which become the letter
  __CPROVER_assert(sizeof("\o{101}") == 7, "\\o{101}");
  __CPROVER_assert("\o{101}"[0] == 'o', "o");
  __CPROVER_assert(sizeof("\N{LATIN SMALL LETTER A}") == 24, "\\N");
  __CPROVER_assert("\N{LATIN SMALL LETTER A}"[1] == '{', "N");
  return 0;
}
