#include <assert.h>
#include <pthread.h>

int g;
pthread_once_t once = PTHREAD_ONCE_INIT;

void increment(void)
{
  g++;
}

int main()
{
  assert(pthread_once(&once, increment) == 0);
  assert(g == 1);
  // the second call does not call increment
  assert(pthread_once(&once, increment) == 0);
  assert(g == 1);
  return 0;
}
