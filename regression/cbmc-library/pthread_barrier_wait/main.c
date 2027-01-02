#include <assert.h>
#include <pthread.h>

int main()
{
  // no pthread_barrier_t on the Mac
#ifndef __APPLE__
  pthread_barrier_t b;
  pthread_barrier_init(&b, 0, 1);
  // each call completes a round of one thread
  assert(pthread_barrier_wait(&b) == PTHREAD_BARRIER_SERIAL_THREAD);
  assert(pthread_barrier_wait(&b) == PTHREAD_BARRIER_SERIAL_THREAD);
#endif
  return 0;
}
