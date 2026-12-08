#include <assert.h>
#include <pthread.h>
#include <semaphore.h>

int data;
sem_t s;

void *thread(void *arg)
{
  sem_wait(&s);
  data = 1;
  // main does not write data before this thread's sem_post
  assert(data == 1);
  sem_post(&s);
  return 0;
}

int main()
{
  sem_init(&s, 0, 1);
  pthread_t t;
  pthread_create(&t, 0, thread, 0);
  sem_wait(&s);
  data = 2;
  assert(data == 2);
  sem_post(&s);
  pthread_join(t, 0);
  return 0;
}
