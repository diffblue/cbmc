// as main.c, without the registration of release
#include <stdlib.h>

int *p;

int main(void)
{
  p = malloc(sizeof(int));
  return 0;
}
