#include <assert.h>
#include <errno.h>
#include <pthread.h>

pthread_rwlock_t rw = PTHREAD_RWLOCK_INITIALIZER;
int writer_failed;

void writer(void)
{
  // main may hold rw for reading
  if(pthread_rwlock_trywrlock(&rw) == EBUSY)
    writer_failed = 1;
  else
    pthread_rwlock_unlock(&rw);
}

int main()
{
__CPROVER_ASYNC_1:
  writer();
  if(pthread_rwlock_tryrdlock(&rw) == 0)
  {
    __CPROVER_assume(writer_failed);
    assert(0); // reachable: the writer's trywrlock fails while main reads
    pthread_rwlock_unlock(&rw);
  }
  return 0;
}
