#include <stddef.h>

// U+00E9, U+65E5 and U+672C, then a control character (U+0085), a
// noncharacter (U+FFFE) and a lone surrogate (U+D800), each followed by a
// hexadecimal digit
const wchar_t wide[] =
  L"caf\u00e9 \u65e5\u672c\x85"
  L"a\xfffe"
  L"b\xd800"
  L"c";

int main(void)
{
  __CPROVER_assert(wide[3] == 0xe9, "holds");
  return 0;
}
