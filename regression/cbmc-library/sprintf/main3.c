#include <stdio.h>
#include <stdlib.h>

int main()
{
  char *heap = malloc(8);
  if(heap == NULL)
    return 0;
  // the output is 9 characters long, plus the terminator
  sprintf(heap, "user=%s", "abcd");
  free(heap);
  return 0;
}
