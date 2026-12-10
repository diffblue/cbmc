#include <assert.h>
#include <errno.h>
#include <semaphore.h>

// (pthreads-win32)
int sem_post_multiple(sem_t *sem, int number);

int main()
{
  sem_t s;
  sem_init(&s, 0, 1);
  assert(sem_post_multiple(&s, 2) == 0);
  int value;
  sem_getvalue(&s, &value);
  assert(value == 3);
  assert(sem_post_multiple(&s, 0) == -1 && errno == EINVAL);
  assert(sem_post_multiple(&s, 2147483647) == -1 && errno == ERANGE);
  return 0;
}
