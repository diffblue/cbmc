// N3220 7.24.4.2/2: atexit registers a function to be called at normal
// program termination, also when another thread than the one terminating the
// program registers it.
#include <pthread.h>
#include <stdlib.h>

int called = 0;

void handler(void)
{
  called = 1;
}

void check(void)
{
  __CPROVER_assert(called == 1, "registered by the thread, called at exit");
  __CPROVER_assert(0, "WRONG (must FAIL)");
}

void *body(void *arg)
{
  (void)arg;
  atexit(handler);
  return 0;
}

int main(void)
{
  atexit(check);
  pthread_t thread;
  pthread_create(&thread, 0, body, 0);
  pthread_join(thread, 0);
  return 0;
}
