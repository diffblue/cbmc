#include <assert.h>
#include <pthread.h>

pthread_rwlock_t rw = PTHREAD_RWLOCK_INITIALIZER;
int reader_done;

void reader(void)
{
  // main holds rw for reading: this thread may too
  pthread_rwlock_rdlock(&rw);
  pthread_rwlock_unlock(&rw);
  reader_done = 1;
}

int main()
{
  pthread_rwlock_rdlock(&rw);
__CPROVER_ASYNC_1:
  reader();
  __CPROVER_assume(reader_done);
  assert(0); // reachable: the reader's lock returns while main holds rw
  pthread_rwlock_unlock(&rw);
  return 0;
}
