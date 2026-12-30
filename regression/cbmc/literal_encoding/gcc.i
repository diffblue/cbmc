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
  return 0;
}
