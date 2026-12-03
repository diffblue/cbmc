#include <pthread.h>

struct S
{
  int a;
  int b;
};

_Thread_local struct S s = {1, 2};
_Thread_local int arr[2] = {3, 4};

void *thr(void *arg)
{
  // Taking the addresses makes the thread's accesses to s and arr shared.
  struct S *ps = &s;
  int *pa = &arr[1];
  __CPROVER_assert(s.a == 1 && ps->b == 2, "struct thread-local");
  __CPROVER_assert(arr[0] == 3 && *pa == 4, "array thread-local");
  return 0;
}

int main()
{
  s.a = 10;
  arr[1] = 40;
  pthread_t t;
  pthread_create(&t, 0, thr, 0);
  pthread_join(t, 0);
  __CPROVER_assert(s.a == 10 && s.b == 2 && arr[1] == 40, "main's copies");
  return 0;
}
