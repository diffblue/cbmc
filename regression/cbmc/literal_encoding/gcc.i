int main(void)
{
  // u8 string literals hold UTF-8 code units, as ordinary ones do
  __CPROVER_assert(sizeof(u8"\377") == 2, "u8, octal");
  __CPROVER_assert((unsigned char)u8"\377"[0] == 0xff, "u8, octal value");
  __CPROVER_assert(sizeof(u8"é") == 3, "u8, UTF-8 source");
  __CPROVER_assert((unsigned char)u8"é"[1] == 0xa9, "u8, second byte");

  // gcc keeps the low byte of an escape sequence out of range (with a
  // warning; clang rejects it)
  __CPROVER_assert(sizeof(u8"\x20ac") == 2, "u8, out of range");
  __CPROVER_assert((unsigned char)u8"\x20ac"[0] == 0xac, "u8, low byte");

  // wide string literals hold the code points of the UTF-8 source
  __CPROVER_assert(sizeof(L"é") == 2 * sizeof(L""[0]), "L, UTF-8 source");
  __CPROVER_assert(L"é"[0] == 0xe9, "L, code point");
  __CPROVER_assert(sizeof(L"😀") == 2 * sizeof(L""[0]), "L, 32 bits");
  __CPROVER_assert(L"😀"[0] == 0x1f600, "L, beyond 0xffff");
  __CPROVER_assert(u"é"[0] == 0xe9 && u"é"[1] == 0, "u, code point");
  __CPROVER_assert(sizeof(u"😀") == 3 * sizeof(u""[0]), "u, surrogates");
  __CPROVER_assert(u"😀"[0] == 0xd83d && u"😀"[1] == 0xde00, "u, pair");
  __CPROVER_assert(u"\U0001F600"[1] == 0xde00, "u, universal character");
  __CPROVER_assert(U"😀"[0] == 0x1f600, "U, code point");
  __CPROVER_assert(L'é' == 0xe9, "L constant");
  __CPROVER_assert(u'é' == 0xe9, "u constant");
  __CPROVER_assert(U'😀' == 0x1f600, "U constant");

  // the prefix of a concatenation applies to all its parts
  __CPROVER_assert((L"a" "é")[1] == 0xe9, "L and none");
  __CPROVER_assert((L"a" "\x100")[1] == 0x100, "L and none, escape");
  __CPROVER_assert(("" u"😀")[1] == 0xde00, "none and u");

  // gcc gives a character constant with a prefix and more than one code
  // unit the last one, with a warning; clang rejects it (see also
  // regression/cbmc/multi_character_literals)
  __CPROVER_assert(u'😀' == 0xde00, "u, surrogate pair");
  __CPROVER_assert(L'aé' == 0xe9, "L, last character");
  __CPROVER_assert(L'éa' == 'a', "L, last character, ASCII");
  __CPROVER_assert(U'a😀' == 0x1f600, "U, last character");

  // gcc makes a character constant without a prefix whose character has
  // more than one byte a multi-character constant, with a warning; clang
  // rejects it
  __CPROVER_assert('é' == 0xc3a9, "multi-character constant");
  __CPROVER_assert('\u00e9' == 0xc3a9, "universal character name");
  return 0;
}
