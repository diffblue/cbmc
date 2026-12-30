#include <assert.h>

// char16_t and char32_t are typedef names of <uchar.h>, which this file does
// not include, so it may declare them differently.
typedef int char16_t;
typedef long long char32_t;

int main()
{
  char16_t x = -1;
  char32_t y = -2;
  assert(sizeof(u"ab") == 3 * 2);
  assert(sizeof(U"ab") == 3 * 4);
  assert(x < 0);
  assert(y < 0);
  return 0;
}
