#include <string.h>

int main(void)
{
  // strlen has no body after linking, but cbmc uses the model of strlen from
  // the CPROVER C library
  __CPROVER_assert(strlen("ab") == 2, "library strlen");
  return 0;
}
