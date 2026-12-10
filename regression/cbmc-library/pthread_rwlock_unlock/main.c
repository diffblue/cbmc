#include <assert.h>
#include <pthread.h>
pthread_rwlock_t rw = PTHREAD_RWLOCK_INITIALIZER;
int main()
{
  // two read locks (POSIX: a thread may hold several), released twice
  assert(pthread_rwlock_tryrdlock(&rw) == 0);
  assert(pthread_rwlock_tryrdlock(&rw) == 0);
  pthread_rwlock_unlock(&rw);
  // one read lock is still held: a write lock must fail
  assert(pthread_rwlock_trywrlock(&rw) != 0);
  pthread_rwlock_unlock(&rw);
  return 0;
}
