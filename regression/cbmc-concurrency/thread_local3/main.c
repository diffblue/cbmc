#include <pthread.h>

_Thread_local int l1;     // zero-initialized
_Thread_local int l2 = 5; // explicitly initialized

void *thr(void *arg)
{
  // Taking the addresses makes the thread's accesses to l1 and l2 shared.
  int *p1 = &l1;
  int *p2 = &l2;
  __CPROVER_assert(l1 == 0, "zero-initialized thread-local");
  __CPROVER_assert(*p2 == 5, "initialized thread-local through a pointer");
  *p2 += 1;
  __CPROVER_assert(l2 == 6 && *p1 == 0, "thread updates its own copy");
  return 0;
}

int main()
{
  l1 = 1;
  l2 = 10;
  pthread_t t;
  pthread_create(&t, 0, thr, 0);
  pthread_join(t, 0);
  __CPROVER_assert(l1 == 1 && l2 == 10, "main's copies are untouched");
  return 0;
}
