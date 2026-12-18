#include <assert.h>
#include <pthread.h>
#include <semaphore.h>

int data;
sem_t ready;

void *consumer(void *arg)
{
  sem_wait(&ready);
  assert(data == 42);
  return 0;
}

int main()
{
  sem_init(&ready, 0, 0);
  pthread_t t;
  pthread_create(&t, 0, consumer, 0);
  data = 42;
  sem_post(&ready);
  pthread_join(t, 0);
  int value;
  sem_getvalue(&ready, &value);
  assert(value == 0);
  assert(sem_trywait(&ready) == -1);
  return 0;
}
