#include <assert.h>

const char *a(void);
const char *b(void);

int main(void)
{
  // two static objects, one in each translation unit
  assert(a() != b());
  assert(a()[0] == 'g');
#ifdef SAME
  assert(b()[0] == 'g');
#else
  assert(b()[0] == 'p');
#endif
  return 0;
}
