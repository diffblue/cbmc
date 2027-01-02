#include <stdlib.h>

char g;

void decl(void)
{
  __CPROVER_field_decl_global("field", (char)0);
}

int f(int x) __CPROVER_requires(x < 100)
  __CPROVER_ensures(__CPROVER_return_value == x + 1)
{
  char *p = malloc(1);
  __CPROVER_set_field(p, "field", 2);
  __CPROVER_set_field(&g, "field", 1);
  __CPROVER_assert(__CPROVER_get_field(p, "field") == 2, "shadow memory of p");
  free(p);
  return x + 1;
}

int main()
{
  if(0)
    decl();
  int x;
  f(x);
  __CPROVER_assert(__CPROVER_get_field(&g, "field") == 1, "shadow memory of g");
  return 0;
}
