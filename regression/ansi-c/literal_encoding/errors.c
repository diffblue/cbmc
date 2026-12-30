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
#endif
}
