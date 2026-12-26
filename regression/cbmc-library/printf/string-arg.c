#include <stdio.h>
#include <stdlib.h>

int main()
{
  char *p = malloc(4);
  if(p == NULL)
    return 0;
  p[0] = 'a';
  p[1] = '\0';
  // the arguments of the other conversions are skipped correctly
  printf("%d %ld %s|%*d %5.2f %%\n", 1, 2L, p, 3, 4, 1.0);
  free(p);
  // use after free: the argument of %s is read
  printf("%d %s\n", 3, p);
  return 0;
}
