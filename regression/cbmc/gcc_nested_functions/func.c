#include <string.h>

int main(void)
{
  int nested(void)
  {
    __CPROVER_assert(strcmp(__func__, "nested") == 0, "nested __func__");
    return 1;
  }

  nested();

  // Parsing continues inside main after the nested function definition, and
  // __func__ must expand to the name of the enclosing function again.
  __CPROVER_assert(strcmp(__func__, "main") == 0, "outer __func__ is main");

  return 0;
}
