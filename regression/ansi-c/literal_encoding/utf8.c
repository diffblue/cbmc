#define CONCAT(a, b) a##b
#define CONCAT2(a, b) CONCAT(a, b)

#define STATIC_ASSERT(condition)                                               \
  int CONCAT2(some_array, __LINE__)[(condition) ? 1 : -1]

// UTF-8 string literals hold the same code units as ordinary ones: the
// UTF-8 bytes of the source, and one byte per octal or hexadecimal escape
// sequence (C11 6.4.5p6).
STATIC_ASSERT(sizeof(u8"\377") == 2);
STATIC_ASSERT((unsigned char)u8"\377"[0] == 0xff);
STATIC_ASSERT(sizeof(u8"\x41\101") == 3);
STATIC_ASSERT(sizeof(u8"é") == 3);
STATIC_ASSERT((unsigned char)u8"é"[0] == 0xc3);
STATIC_ASSERT((unsigned char)u8"é"[1] == 0xa9);
STATIC_ASSERT(sizeof(u8"😀") == 5);
STATIC_ASSERT(sizeof(u8"\u00e9") == 3);
STATIC_ASSERT((unsigned char)u8"\u00e9"[1] == 0xa9);
STATIC_ASSERT(sizeof(u8"\U0001F600") == 5);
STATIC_ASSERT(
  sizeof(u8""
         "\377") == 2);
STATIC_ASSERT(
  sizeof("\377"
         u8"é") == 4);

int main(void)
{
  return 0;
}
