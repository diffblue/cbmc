#include <assert.h>
#include <errno.h>
#include <semaphore.h>

int main()
{
  sem_t s;
  sem_init(&s, 0, 0);
  assert(sem_post(&s) == 0);
  int value;
  sem_getvalue(&s, &value);
  assert(value == 1);
  // at SEM_VALUE_MAX (INT_MAX with glibc): EOVERFLOW
  sem_init(&s, 0, 2147483647u);
  assert(sem_post(&s) == -1 && errno == EOVERFLOW);
  return 0;
}
