#include <assert.h>
#include <string.h>

int main()
{
  const char s[] = "hello\nworld";
  // C23 7.26.5.4: the length of the initial segment without characters of
  // the second string
  assert(strcspn(s, "\n") == 5);
  assert(strcspn(s, "ol") == 2);
  assert(strcspn(s, "xyz") == 11);
  assert(strcspn(s, "") == 11);
  assert(strcspn("", "ol") == 0);
  assert(strcspn(s, "h") == 0);
  return 0;
}
