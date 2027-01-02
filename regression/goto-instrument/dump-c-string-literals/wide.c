#include <assert.h>
#include <stddef.h>

// String splicing separates escape sequences from the characters that follow
// them and question marks from each other (no trigraphs).
wchar_t wide[] =
  L"a\0"
  L"1\x7f\xe9\x20ac?"
  L"?=\"";
// the terminating zero does not fit
wchar_t truncated[2] = L"ab";

// char16_t and char32_t string literals; not via pointers, as CBMC reports
// spurious bounds violations for pointers to wide string literals
#define UTF16                                                                  \
  u"a\0"                                                                       \
  u"1\x20ac\xd83d\xde00"
#define UTF32                                                                  \
  U"\x1"                                                                       \
  U"f\U0001F600"

int main()
{
  assert(sizeof(wide) == 11 * sizeof(wchar_t));
  assert(wide[0] == 'a');
  assert(wide[1] == 0);
  assert(wide[2] == '1');
  assert(wide[3] == 0x7f);
  assert(wide[4] == 0xe9);
  assert(wide[5] == 0x20ac);
  assert(wide[6] == '?');
  assert(wide[7] == '?');
  assert(wide[8] == '=');
  assert(wide[9] == '"');
  assert(wide[10] == 0);

  assert(truncated[0] == 'a');
  assert(truncated[1] == 'b');

  assert(UTF16[0] == 'a');
  assert(UTF16[1] == 0);
  assert(UTF16[2] == '1');
  assert(UTF16[3] == 0x20ac);
  assert(UTF16[4] == 0xd83d);
  assert(UTF16[5] == 0xde00);
  assert(UTF16[6] == 0);

  assert(UTF32[0] == 1);
  assert(UTF32[1] == 'f');
  assert(UTF32[2] == 0x1f600);
  assert(UTF32[3] == 0);

  // The element types char16_t and char32_t are typedef names of <uchar.h>,
  // which this file does not include: the dump must not use these names in
  // sizeof, casts or declarations.
  __typeof__(UTF16[0]) c16 = (__typeof__(UTF16[0]))UTF32[2];
  __typeof__(UTF32[0]) *p32 = UTF32;
  assert(sizeof(UTF16) == 7 * 2);
  assert(sizeof(UTF32) == 4 * 4);
  assert(sizeof(c16) == 2);
  assert(sizeof(*p32) == 4);
  assert(c16 == 0xf600);
  assert(p32 != 0);
  return 0;
}
