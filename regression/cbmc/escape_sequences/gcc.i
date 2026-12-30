int main(void)
{
  // gcc accepts universal character names from 0x110000 to 0x7fffffff (with
  // a warning) and encodes them in up to six bytes, as in RFC 2279
  __CPROVER_assert(sizeof("\U00110000") == 5, "four bytes");
  __CPROVER_assert(
    "\U00110000"[0] == (char)0xf4 && "\U00110000"[1] == (char)0x90,
    "U+110000");
  __CPROVER_assert(sizeof("\U00200000") == 6, "five bytes");
  __CPROVER_assert(
    "\U00200000"[0] == (char)0xf8 && "\U00200000"[1] == (char)0x88,
    "U+200000");
  __CPROVER_assert(sizeof("\U04000000") == 7, "six bytes");
  __CPROVER_assert(
    "\U04000000"[0] == (char)0xfc && "\U04000000"[1] == (char)0x84,
    "U+4000000");
  __CPROVER_assert(
    "\U7fffffff"[0] == (char)0xfd && "\U7fffffff"[5] == (char)0xbf,
    "U+7FFFFFFF");
  __CPROVER_assert(L"\U7fffffff"[0] == 0x7fffffff, "wide");
  __CPROVER_assert(U"\U00110000"[0] == 0x110000, "char32_t");

  // gcc keeps the low-order bits of octal and hexadecimal escape sequences
  // whose values do not fit (with a warning)
  __CPROVER_assert(sizeof("\x100") == 2 && "\x100"[0] == 0, "\\x100");
  __CPROVER_assert("\x141"[0] == 'A', "\\x141");
  __CPROVER_assert("\x1000000041"[0] == 'A', "more than 32 bits");
  __CPROVER_assert("\400"[0] == 0, "\\400");
  __CPROVER_assert("\501"[0] == 'A', "\\501");
  __CPROVER_assert('\x141' == 'A', "character constant");
  __CPROVER_assert(L"\x123456789"[0] == 0x23456789, "wchar_t");
  __CPROVER_assert(L"\x100000041"[0] == 0x41, "wchar_t, more than 32 bits");
  __CPROVER_assert(u"\x10000"[0] == 0, "char16_t");
  __CPROVER_assert(u'\x10041' == 0x41, "char16_t constant");

  // the same with delimited escape sequences
  __CPROVER_assert(sizeof("\u{110000}") == 5, "\\u{110000}");
  __CPROVER_assert("\x{100}"[0] == 0, "\\x{100}");
  __CPROVER_assert("\x{1000000041}"[0] == 'A', "\\x{1000000041}");
  __CPROVER_assert("\o{501}"[0] == 'A', "\\o{501}");
  __CPROVER_assert(L"\o{40000000101}"[0] == 0101, "\\o{40000000101}");

  // gcc accepts universal character names below 0xa0 before C23 (with a
  // pedantic warning; clang rejects them)
  __CPROVER_assert(sizeof("\u0041") == 2 && "\u0041"[0] == 'A', "\\u0041");
  __CPROVER_assert(L'\u0000' == 0 && '\U0000009f' == 0xc29f, "\\u0000");
  return 0;
}
