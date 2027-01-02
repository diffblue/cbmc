#include <assert.h>
#include <pthread.h>
#include <stdint.h>

void *worker(void *arg)
{
  pthread_exit((void *)(uintptr_t)42);
  return 0;
}

int main(void)
{
  pthread_t t;
  uintptr_t res = 1;
  pthread_create(&t, 0, worker, 0);
  pthread_join(t, (void **)&res);
  assert(res == 42);
  return 0;
}
