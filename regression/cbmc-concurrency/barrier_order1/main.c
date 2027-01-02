#include <assert.h>
#include <pthread.h>

enum
{
  N = 2
};
int partial[N];
pthread_barrier_t barrier;

void *worker(void *arg)
{
  int id = (int)(long)arg;
  partial[id] = id + 1;
  pthread_barrier_wait(&barrier);
  // all partial results are there
  assert(partial[0] + partial[1] == 3);
  return 0;
}

int main()
{
  pthread_t t[N];
  pthread_barrier_init(&barrier, 0, N);
  for(int i = 0; i < N; i++)
    pthread_create(&t[i], 0, worker, (void *)(long)i);
  for(int i = 0; i < N; i++)
    pthread_join(t[i], 0);
  return 0;
}
