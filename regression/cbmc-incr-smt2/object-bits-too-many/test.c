#include <assert.h>
#include <stdlib.h>

// Regression test for the object-bits bound check in the incremental SMT2
// backend (convert_expr_to_smt). Allocating more objects than 2^object_bits
// must raise the shared "too many addressed objects" diagnostic. (The
// overflowing-shift regime is covered by unit tests, as --object-bits cannot
// exceed the pointer width.)
int main()
{
  for(int i = 0; i < 20; ++i)
  {
    char *p = malloc(1);
    assert(p != 0);
  }
  return 0;
}
