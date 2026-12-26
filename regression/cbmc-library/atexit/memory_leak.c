// The functions registered with atexit run before the end of the program, at
// which --memory-leak-check (and, in exit, --memory-cleanup-check) checks for
// memory that was not freed.
#include <stdlib.h>

int *p;

void release(void)
{
  free(p);
}

int main(void)
{
  p = malloc(sizeof(int));
#ifndef NO_RELEASE
  atexit(release);
#endif
#ifdef CALL_EXIT
  exit(0);
#endif
  return 0;
}
