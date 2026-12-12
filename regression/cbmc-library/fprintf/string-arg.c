#include <stdio.h>
#include <stdlib.h>

int main()
{
  char *p = malloc(4);
  if(p == NULL)
    return 0;
  p[0] = 'a';
  p[1] = '\0';
  fprintf(stderr, "%s\n", p);
  free(p);
  // use after free: vfprintf reads the argument of %s
  fprintf(stdout, "%s\n", p);
  return 0;
}
