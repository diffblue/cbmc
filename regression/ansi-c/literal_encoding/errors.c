int main(void)
{
#ifdef U8_OUT_OF_RANGE
  // gcc: warning, clang: error: hex escape sequence out of range
  return sizeof(u8"\x20ac");
#endif
}
