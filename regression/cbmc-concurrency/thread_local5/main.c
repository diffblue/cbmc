#include <pthread.h>

_Thread_local int l = 5;

void *thr(void *arg)
{
  return 0;
}

int main()
{
  // Taking the address makes main's accesses to l shared once a thread runs.
  int *p = &l;
  pthread_t t;
  pthread_create(&t, 0, thr, 0);
  __CPROVER_assert(*p == 5, "main sees its initialized thread-local");
  return 0;
}
