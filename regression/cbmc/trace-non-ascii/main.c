int main(void)
{
  // "caf\u00e9 \u65e5\u672c" in UTF-8
  const char *utf8 = "caf\xc3\xa9 \xe6\x97\xa5\xe6\x9c\xac";
  // bytes that are not well-formed UTF-8: an invalid byte, a truncated
  // sequence, an overlong encoding of '/' and an encoded surrogate (U+D800)
  const char *invalid =
    "\xff"
    "a\xc3(\xc0\xaf\xed\xa0\x80";
  // control characters (U+0001, U+0085) and a noncharacter (U+FFFE)
  const char *control = "\x01\xc2\x85\xef\xbf\xbe";
  __CPROVER_assert(utf8 != "caf\xc3\xa9", "different objects");
  __CPROVER_assert(invalid[0] == 'a', "fails");
  return 0;
}
