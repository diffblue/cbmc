#include <wchar.h>

int main()
{
  char *s = "abc";
  int i = 0;
  _Bool c;
  char *p = c ? s : (char *)&i;

  // String literals cannot be modified, havocking them has no effect.
  __CPROVER_havoc_object(s);
  __CPROVER_assert(s[0] == 'a', "string literal unchanged");

  __CPROVER_havoc_object(p);
  __CPROVER_assert(i == 0, "i may be havocked"); // should fail

  // A pointer into the middle of a string literal.
  __CPROVER_havoc_object(s + 1);
  __CPROVER_assert(s[1] == 'b', "offset into string literal unchanged");

  // Wide and Unicode string literals are arrays rather than string constants.
  const wchar_t *w = L"abc";
  __CPROVER_havoc_object((void *)w);
  __CPROVER_assert(w[0] == L'a', "wide string literal unchanged");

  const unsigned short *u16 = (const unsigned short *)u"abc";
  __CPROVER_havoc_object((void *)u16);
  __CPROVER_assert(u16[0] == 'a', "UTF-16 string literal unchanged");

  const unsigned int *u32 = (const unsigned int *)U"abc";
  __CPROVER_havoc_object((void *)(u32 + 1));
  __CPROVER_assert(
    u32[1] == 'b', "offset into UTF-32 string literal unchanged");

  return 0;
}
