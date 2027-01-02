int main(void)
{
  // wchar_t has 16 bits, so L literals hold UTF-16 code units
  __CPROVER_assert(sizeof(L""[0]) == 2, "wchar_t");
  __CPROVER_assert(sizeof(L"é") == 4 && L"é"[0] == 0xe9, "L, UTF-8 source");
  __CPROVER_assert(sizeof(L"😀") == 6, "L, surrogate pair");
  __CPROVER_assert(L"😀"[0] == 0xd83d && L"😀"[1] == 0xde00, "L, pair");
  __CPROVER_assert(L"\U0001F600"[0] == 0xd83d, "L, universal character");
  __CPROVER_assert(L'é' == 0xe9, "L constant");

  // Visual Studio takes the first code unit of an L character constant with
  // more than one (see also regression/cbmc/multi_character_literals)
  __CPROVER_assert(L'éa' == 0xe9, "L, first character");
  __CPROVER_assert(L'\U0001F600' == 0xd83d, "L, surrogate pair");
  return 0;
}
