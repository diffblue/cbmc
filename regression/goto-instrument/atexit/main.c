// The functions registered with atexit run before the end of the program,
// where the leak check that goto-instrument adds (--memory-leak-check) is.
#include <stdlib.h>

int *p;

void release(void)
{
  free(p);
}

int main(void)
{
  p = malloc(sizeof(int));
  atexit(release);
  return 0;
}
