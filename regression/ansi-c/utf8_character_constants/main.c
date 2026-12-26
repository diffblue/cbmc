// C23 6.4.4.4: a UTF-8 character constant has type char8_t, which is
// unsigned char, and its value is a single UTF-8 code unit
_Static_assert(sizeof(u8'x') == 1, "size");
_Static_assert(
  _Generic(u8'x', unsigned char: 1, int: 2, default: 3) == 1,
  "type");
_Static_assert(u8'x' == 'x', "value");
_Static_assert(u8'\xff' == 255, "hexadecimal escape sequence");
_Static_assert(u8'\377' == 255, "octal escape sequence");
_Static_assert(u8'\u0041' == 'A', "universal character name");
_Static_assert(u8'\0' == 0, "null character");
_Static_assert(u8'\'' == '\'', "quote");
_Static_assert(-u8'\x01' == -1, "integer promotion to int");

#ifdef UNKNOWN_ESCAPE_SEQUENCE
// 8 and 9 are not octal digits, so \8 and \9 are not escape sequences; GCC
// and Clang warn and take them to mean the characters 8 and 9
_Static_assert(u8'\8' == '8', "unknown escape sequence");
_Static_assert(u8'\9' == '9', "unknown escape sequence");
#endif

// u8 remains an ordinary identifier
int u8 = 1;

// as used by Autoconf 2.72's C23 test program
_Static_assert((!sizeof u8"\xFF") == (!u8'x'), "autoconf");

int main(void)
{
  return u8 - 1;
}
