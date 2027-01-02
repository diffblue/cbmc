#include <assert.h>
#include <errno.h>
#include <pthread.h>

pthread_barrier_t barrier;
int serial_main, serial_thread;

void *thread(void *arg)
{
  serial_thread =
    pthread_barrier_wait(&barrier) == PTHREAD_BARRIER_SERIAL_THREAD;
  return 0;
}

int main()
{
  assert(pthread_barrier_init(&barrier, 0, 0) == EINVAL);
  pthread_barrier_init(&barrier, 0, 2);
  pthread_t t;
  pthread_create(&t, 0, thread, 0);
  int r = pthread_barrier_wait(&barrier);
  assert(r == 0 || r == PTHREAD_BARRIER_SERIAL_THREAD);
  serial_main = r == PTHREAD_BARRIER_SERIAL_THREAD;
  pthread_join(t, 0);
  // exactly one thread of the round gets PTHREAD_BARRIER_SERIAL_THREAD
  assert(serial_main + serial_thread == 1);
  // POSIX leaves which one unspecified: either may
  assert(!serial_main);
  assert(!serial_thread);
  return 0;
}
