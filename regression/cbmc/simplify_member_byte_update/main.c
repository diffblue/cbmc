#include <string.h>

struct s
{
  unsigned n;
  char buf[16];
  char tail;
} g;

char src[16];

int main(void)
{
  unsigned size;
  __CPROVER_assume(size <= sizeof(g.buf));
  g.n = 1;
  // A copy of non-constant size into buf does not change n, so symbolic
  // execution can still decide the loop's exit condition below.
  memcpy(g.buf, src, size);
  unsigned k = 0;
  for(unsigned i = 0; i < g.n; i++)
    k++;
  __CPROVER_assert(k == 1, "the loop runs once");
  return 0;
}
