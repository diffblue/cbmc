#include <assert.h>
#include <errno.h>
#include <semaphore.h>

int main()
{
  sem_t s;
  sem_init(&s, 0, 1);
  assert(sem_trywait(&s) == 0);
  // the value is 0
  assert(sem_trywait(&s) == -1 && errno == EAGAIN);
  return 0;
}
