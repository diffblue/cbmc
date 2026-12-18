#include <assert.h>
#include <errno.h>
#include <semaphore.h>

int main()
{
  sem_t s;
  // POSIX: EINVAL where the value exceeds SEM_VALUE_MAX
  assert(sem_init(&s, 0, 2147483648u) == -1 && errno == EINVAL);
  assert(sem_init(&s, 0, 2) == 0);
  int value;
  sem_getvalue(&s, &value);
  assert(value == 2);
  return 0;
}
