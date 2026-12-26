#include <assert.h>
#include <errno.h>
#include <pthread.h>

int main()
{
  // no pthread_barrier_t on the Mac
#ifndef __APPLE__
  pthread_barrier_t b;
  assert(pthread_barrier_init(&b, 0, 0) == EINVAL);
  assert(pthread_barrier_init(&b, 0, 1) == 0);
  // a round of one thread: it gets PTHREAD_BARRIER_SERIAL_THREAD at once
  assert(pthread_barrier_wait(&b) == PTHREAD_BARRIER_SERIAL_THREAD);
#endif
  return 0;
}
