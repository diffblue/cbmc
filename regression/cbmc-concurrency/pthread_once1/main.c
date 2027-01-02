#include <assert.h>
#include <pthread.h>

int value;
int calls;
int reader_done;
pthread_once_t once = PTHREAD_ONCE_INIT;

void init(void)
{
  value = 42;
  ++calls;
}

void reader(void)
{
  pthread_once(&once, init);
  // pthread_once returns only once init has returned, in whichever thread
  assert(value == 42);
  reader_done = 1;
}

int main()
{
__CPROVER_ASYNC_1:
  reader();
  pthread_once(&once, init);
  assert(value == 42);
  __CPROVER_assume(reader_done);
  // init ran once
  assert(calls == 1);
  return 0;
}
