#include <pthread.h>

_Thread_local int l;

void f(void)
{
  // Taking the address makes accesses to l shared once a thread runs.
  int *p = &l;
  __CPROVER_assert(*p == 1, "sees the write made before f was entered");
}

void *thr(void *arg)
{
  return 0;
}

int main()
{
  pthread_t t;
  pthread_create(&t, 0, thr, 0);
  l = 1;
  f();
  return 0;
}
