// --stdlib selects the library of C++ files only: a C file is preprocessed
// with clang (which --stdlib selects), but without -stdlib=, which clang
// would report as an unused argument.
#include <stdlib.h>

int main()
{
  int x = abs(-1);
  __CPROVER_assert(x == 1, "abs");
  return 0;
}
