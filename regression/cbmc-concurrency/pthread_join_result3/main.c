#include <assert.h>
#include <pthread.h>

static int A, B;

void *t(void *a)
{
  return &B;
}

int main(void)
{
  pthread_t th;
  void *res = &A;
  pthread_create(&th, 0, t, 0);
  pthread_join(th, &res);
  assert(res == &B);
  assert(res == &A);
  return 0;
}
