#include <assert.h>
#include <pthread.h>

pthread_barrier_t b;
pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
int passed, serial;

void *thread(void *arg)
{
  int r = pthread_barrier_wait(&b);
  pthread_mutex_lock(&m);
  ++passed;
  serial += r == PTHREAD_BARRIER_SERIAL_THREAD;
  pthread_mutex_unlock(&m);
  return 0;
}

int main()
{
  // four threads, two per round: two rounds
  pthread_barrier_init(&b, 0, 2);
  pthread_t t[4];
  for(int i = 0; i < 4; i++)
    pthread_create(&t[i], 0, thread, 0);
  for(int i = 0; i < 4; i++)
    pthread_join(t[i], 0);
  assert(passed == 4);
  assert(serial == 2);
  return 0;
}
