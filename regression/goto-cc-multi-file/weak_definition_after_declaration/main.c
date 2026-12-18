#include <assert.h>

// Declarations without the weak attribute, as in a header (Linux:
// include/linux/printk.h declares linux_banner). goto-cc links this file
// first, then weak.c, which defines the objects weak, then strong.c, which
// defines them again. The strong definitions take precedence.
extern const char banner[];
extern int counter;

int main(void)
{
#ifdef __GNUC__
  assert(banner[0] == 's');
  assert(counter == 2);
#endif
  return 0;
}
