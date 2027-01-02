#include <assert.h>
#include <pthread.h>

pthread_barrier_t barrier;

void *thread(void *arg)
{
  pthread_barrier_wait(&barrier);
  assert(0);
  return 0;
}

int main()
{
  // three threads per round, of which there are two: neither passes
  pthread_barrier_init(&barrier, 0, 3);
  pthread_t t;
  pthread_create(&t, 0, thread, 0);
  pthread_barrier_wait(&barrier);
  assert(0);
  return 0;
}
