#include <stdlib.h>

void *(*allocate)(size_t);
void *(*default_allocate)(size_t) = malloc;

int main(void)
{
  if(allocate)
  {
    void *p = allocate(1);
    free(p);
  }
  return 0;
}
