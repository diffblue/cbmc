#include <assert.h>

int main(void)
{
  // C11 6.4.4.4: an octal escape sequence has one to three octal digits
  assert(sizeof("\0123") == 3);
  assert("\0123"[0] == 012);
  assert("\0123"[1] == '3');
  assert(sizeof("\1234") == 3);
  assert("\1234"[0] == 0123);
  assert("\1234"[1] == '4');
  assert(sizeof("\0002") == 3);
  assert("\0002"[0] == 0);
  assert("\0002"[1] == '2');
  assert('\1234' == 0x5334);

  // 8 is no octal digit: this is an unknown escape sequence
  assert(sizeof("\8") == 2);
  assert("\8"[0] == '8');

  // all hexadecimal digits, and exactly four in a universal character name
  assert("\x41g"[0] == 'A');
  assert("\x41g"[1] == 'g');
  assert(sizeof("\u12345") == 5);
  assert("\u12345"[3] == '5');

  // wide string literals
  assert(sizeof(L"\1234") == 3 * sizeof(L""[0]));
  assert(L"\1234"[1] == '4');

  return 0;
}
