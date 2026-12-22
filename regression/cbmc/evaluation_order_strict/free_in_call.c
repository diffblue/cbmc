#include <stdlib.h>
int release(int *p)
{
  free(p);
  return 0;
}
int use(int *p)
{
  return *p;
}
int main(void)
{
  int *p = malloc(sizeof(int));
  if(!p)
    return 0;
  *p = 1;
  int r = use(p) + release(p);
  return r;
}
