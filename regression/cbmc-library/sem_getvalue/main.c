#include <assert.h>
#include <semaphore.h>

int main()
{
  sem_t s;
  sem_init(&s, 0, 3);
  int value = 0;
  assert(sem_getvalue(&s, &value) == 0);
  assert(value == 3);
  return 0;
}
