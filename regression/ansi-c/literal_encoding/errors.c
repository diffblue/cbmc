int main(void)
{
#ifdef U8_OUT_OF_RANGE
  // gcc: warning, clang: error: hex escape sequence out of range
  return sizeof(u8"\x20ac");
#elif defined(MIXED_PREFIXES)
  // gcc and clang: error: unsupported non-standard concatenation of string
  // literals
  return sizeof(
    L"a"
    u"b");
#elif defined(NARROW_TOO_LARGE)
  // gcc: warning: multi-character character constant, 0xc3a9
  // clang: error: character too large for enclosing character literal type
  return 'é';
#elif defined(UTF16_TOO_LARGE)
  // gcc: warning: character not encodable in a single code unit, 0xde00
  // clang: error: character too large for enclosing character literal type
  return u'😀';
#endif
}
