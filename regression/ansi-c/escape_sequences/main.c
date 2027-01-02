#define CONCAT(a, b) a##b
#define CONCAT2(a, b) CONCAT(a, b)

#define STATIC_ASSERT(condition)                                               \
  int CONCAT2(some_array, __LINE__)[(condition) ? 1 : -1]

// C11 6.4.4.4: an octal escape sequence has one to three octal digits.
STATIC_ASSERT(sizeof("\1234") == 3);
STATIC_ASSERT("\1234"[0] == 0123);
STATIC_ASSERT("\1234"[1] == '4');
STATIC_ASSERT(sizeof("\0002") == 3);
STATIC_ASSERT("\0002"[1] == '2');
STATIC_ASSERT(sizeof("\0123") == 3);
STATIC_ASSERT("\18"[0] == 1);
STATIC_ASSERT("\18"[1] == '8');
STATIC_ASSERT(sizeof("\08") == 3);
STATIC_ASSERT('\1234' == 0x5334);
STATIC_ASSERT('\0000' == '0');
STATIC_ASSERT('\18' == 0x138);

// 8 and 9 are no octal digits: gcc and clang warn about an unknown escape
// sequence and take the digit.
STATIC_ASSERT(sizeof("\8") == 2);
STATIC_ASSERT("\8"[0] == '8');
STATIC_ASSERT('\8' == '8');
STATIC_ASSERT('\9' == '9');

// A hexadecimal escape sequence takes all hexadecimal digits that follow.
STATIC_ASSERT(sizeof("\x41g") == 3);
STATIC_ASSERT("\x41g"[1] == 'g');
STATIC_ASSERT(sizeof("\x00000000041") == 2);
STATIC_ASSERT("\x00000000041"[0] == 'A');
STATIC_ASSERT('\x0041' == 'A');

// A universal character name has exactly four (\u) or eight (\U)
// hexadecimal digits; narrow string literals hold its UTF-8 encoding.
STATIC_ASSERT(sizeof("\u00e9a") == 4);
STATIC_ASSERT("\u00e9a"[2] == 'a');
STATIC_ASSERT(sizeof("\u12345") == 5);
STATIC_ASSERT("\u12345"[3] == '5');
STATIC_ASSERT(sizeof("\U000000e9a") == 4);

// The same in wide string literals and character constants.
STATIC_ASSERT(sizeof(L"\1234") == 3 * sizeof(L""[0]));
STATIC_ASSERT(L"\1234"[0] == 0123);
STATIC_ASSERT(L"\1234"[1] == '4');
STATIC_ASSERT(L"\777"[0] == 0777);
STATIC_ASSERT(sizeof(L"\x41g") == 3 * sizeof(L""[0]));
STATIC_ASSERT(sizeof(L"\u12345") == 3 * sizeof(L""[0]));
STATIC_ASSERT(L"\u12345"[0] == 0x1234);
STATIC_ASSERT(L'\8' == '8');
STATIC_ASSERT(L'\u00e9' == 0xe9);
STATIC_ASSERT(sizeof(u"\1234") == 3 * sizeof(u""[0]));
STATIC_ASSERT(sizeof(U"\1234") == 3 * sizeof(U""[0]));
STATIC_ASSERT(sizeof(U"\U0001F600a") == 3 * sizeof(U""[0]));

int main(void)
{
  return 0;
}
