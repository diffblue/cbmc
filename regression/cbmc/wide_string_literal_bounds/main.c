#include <assert.h>
#include <stddef.h>

int main(void)
{
  // Wide, UTF-16 and UTF-32 string literals are array constants: the pointer
  // checks need to know their size.
  const wchar_t *p = L"abc";
  assert(p[0] == L'a');
  assert(p[2] == L'c');
  assert(p[3] == 0);
  assert(__CPROVER_OBJECT_SIZE(p) == 4 * sizeof(wchar_t));
  assert(__CPROVER_OBJECT_SIZE(L"ab") == 3 * sizeof(wchar_t));

  const __typeof__(u"x"[0]) *q = u"xy";
  assert(q[1] == 'y');
  assert(q[2] == 0);
  assert(__CPROVER_OBJECT_SIZE(q) == sizeof(u"xy"));

  const __typeof__(U"x"[0]) *r = U"z";
  assert(r[0] == 'z');
  assert(__CPROVER_OBJECT_SIZE(r) == sizeof(U"z"));

#ifdef OUT_OF_BOUNDS
  return p[4];
#else
  return 0;
#endif
}
