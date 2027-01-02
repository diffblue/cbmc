#include <assert.h>

// wider than any standard floating type
typedef __CPROVER_floatbv[160][100] f160;

int main(void)
{
  f160 w = 1;
  f160 v = w + 1;
  assert(v == 2);
  assert(-w < 0);
  assert(w + 0.5 > 1);
  assert(sizeof(w + 1) == sizeof(f160));
  assert(sizeof(w + 1.0) == sizeof(f160));

  return 0;
}
