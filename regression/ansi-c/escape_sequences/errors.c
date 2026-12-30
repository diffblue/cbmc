int main(void)
{
#ifdef HEX_STRING
  // gcc and clang: error: \x used with no following hex digits
  return sizeof(
    "\x"
    "ok");
#elif defined(HEX_CHARACTER)
  return '\xg';
#elif defined(HEX_WIDE)
  return L'\x';
#elif defined(UCN)
  // gcc and clang: error: incomplete universal character name
  return sizeof("\u00e");
#elif defined(UCN_LONG)
  return sizeof(U"\U00e9");
#elif defined(SURROGATE)
  // gcc: error: \ud800 is not a valid universal character
  return sizeof("\ud800");
#elif defined(UCN_TOO_LARGE)
  // gcc: error: \U80000000 is not a valid universal character
  return sizeof(L"\U80000000");
#elif defined(UCN_BEYOND_UNICODE)
  // gcc: warning: \U00110000 is outside the UCS codespace
  // clang: error: invalid universal character
  return sizeof("\U00110000");
#elif defined(HEX_OUT_OF_RANGE)
  // gcc: warning, clang: error: hex escape sequence out of range
  return sizeof("\x100");
#elif defined(OCTAL_OUT_OF_RANGE)
  // gcc: warning, clang: error: octal escape sequence out of range
  return sizeof("\400");
#elif defined(DELIMITED_EMPTY)
  // gcc: error: empty delimited escape sequence
  return sizeof("\x{}");
#elif defined(DELIMITED_UNTERMINATED)
  // gcc: error: '\u{' not terminated with '}' after \u{e9
  return L'\u{e9';
#elif defined(OCTAL_WITHOUT_BRACE)
  // gcc: error: '\o' not followed by '{'
  return sizeof("\o101");
#elif defined(NAMED)
  // gcc and clang accept named universal characters, CBMC does not
  return sizeof("\N{LATIN SMALL LETTER E WITH ACUTE}");
#elif defined(SURROGATE_DELIMITED)
  return U'\u{dfff}';
#elif defined(UCN_BASIC)
  // gcc: pedantic warning before C23: \u0041 is not a valid universal
  // character name before C23; clang: error before C23: character 'A' cannot
  // be specified by a universal character name; both accept it in C23 and
  // C++11
  return sizeof(
    "\u0024\u0040\u0060\u00a0"
    "\u0041");
#elif defined(UCN_CONTROL)
  // clang: error before C23: universal character name refers to a control
  // character
  return L'\u{9f}';
#endif
}
