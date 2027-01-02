#include <assert.h>
#include <errno.h>
#include <pthread.h>

pthread_rwlock_t rw = PTHREAD_RWLOCK_INITIALIZER;

int main()
{
  // POSIX: a thread may hold several read locks
  assert(pthread_rwlock_rdlock(&rw) == 0);
  assert(pthread_rwlock_rdlock(&rw) == 0);
  assert(pthread_rwlock_trywrlock(&rw) == EBUSY);
  pthread_rwlock_unlock(&rw);
  // one read lock is still held
  assert(pthread_rwlock_trywrlock(&rw) == EBUSY);
  pthread_rwlock_unlock(&rw);
  assert(pthread_rwlock_trywrlock(&rw) == 0);
  return 0;
}
