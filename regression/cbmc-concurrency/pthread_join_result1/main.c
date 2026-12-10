#include <assert.h>
#include <pthread.h>
#include <stdint.h>

void *worker(void *arg)
{
  return (void *)(uintptr_t)42;
}

int main(void)
{
  pthread_t t;
  uintptr_t res = 1;
  pthread_create(&t, 0, worker, 0);
  pthread_join(t, (void **)&res);
  assert(res == 42);
  assert(res == 1);
  return 0;
}
