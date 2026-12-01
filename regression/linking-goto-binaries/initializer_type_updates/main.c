#include <assert.h>

// f is declared without a prototype here and defined with one in one.c:
// linking one.c updates the type of f in the initializer of fp.
int f();
int (*fp)() = f;

int g_value(void);
int k_value(void);

int main()
{
  assert(fp() == 1);
  assert(g_value() == 2);
  assert(k_value() == 3);
  return 0;
}
