#include <assert.h>
#include <stdlib.h>

void *(*allocate)(size_t);

int main(void)
{
  allocate = malloc;
  int *p = allocate(sizeof(int));
  if(p)
  {
    *p = 42;
    assert(*p == 42);
    free(p);
  }
  return 0;
}
