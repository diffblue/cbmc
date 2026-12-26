#include <assert.h>
#include <errno.h>
#include <semaphore.h>
#include <time.h>

int main()
{
  sem_t s;
  struct timespec t = {0, 0};
  sem_init(&s, 0, 1);
  assert(sem_timedwait(&s, &t) == 0);
  // the value is 0, and no other thread posts: the wait times out
  assert(sem_timedwait(&s, &t) == -1 && errno == ETIMEDOUT);
  t.tv_nsec = 1000000000;
  assert(sem_timedwait(&s, &t) == -1 && errno == EINVAL);
  return 0;
}
