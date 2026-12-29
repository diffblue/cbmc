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
#endif
}
