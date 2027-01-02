#include <stdlib.h>

int main()
{
  int c;
  int *p = malloc(sizeof(int));
  if(p == NULL)
    return 0;
  if(c == 0)
    __builtin_abort();
  if(c == 1)
    __builtin_exit(1);
  if(c == 2)
    __builtin__Exit(1);
  free(p);
  return 0;
}
