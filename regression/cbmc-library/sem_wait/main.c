#include <assert.h>
#include <semaphore.h>

int main()
{
  sem_t s;
  sem_init(&s, 0, 1);
  assert(sem_wait(&s) == 0);
  int value;
  sem_getvalue(&s, &value);
  assert(value == 0);
  return 0;
}
