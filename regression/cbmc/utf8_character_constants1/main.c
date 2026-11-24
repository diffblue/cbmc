#include <assert.h>

int main(void)
{
  // C23 6.4.4.4: a UTF-8 character constant has type char8_t, which is
  // unsigned char
  unsigned char c = u8'x';
  assert(c == 'x');
  assert(sizeof(u8'x') == 1);
#ifdef __GNUC__
  // CBMC does not support _Generic in Visual Studio mode
  assert(_Generic(u8'x', unsigned char: 1, int: 2, default: 3) == 1);
#endif

  // the value is non-negative, irrespective of the signedness of char
  int i = u8'\xff';
  assert(i == 255);
  assert(u8'\200' > 0);
  assert(u8'\u007f' == 127);

  // unsigned char promotes to int
  assert(u8'\0' - 1 < 0);

  // this assertion fails, demonstrating that the constant is evaluated
  assert(c != u8'x');
  return 0;
}
