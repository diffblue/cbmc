/* FUNCTION: sem_init */

#include <semaphore.h>

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

// The value of a semaphore is an int at the start of the sem_t (which is
// at least as large on all supported platforms).
int sem_init(sem_t *sem, int pshared, unsigned int value)
{
__CPROVER_HIDE:;
  (void)pshared;

#ifdef __CPROVER_CUSTOM_BITVECTOR_ANALYSIS
  __CPROVER_set_must(sem, "sem-init");
  __CPROVER_clear_may(sem, "sem-destroyed");
#endif

  // POSIX: fails with EINVAL where value exceeds SEM_VALUE_MAX (INT_MAX
  // with glibc)
  if(value > 2147483647u)
  {
    errno = EINVAL;
    return -1;
  }
  *(int *)sem = (int)value;
  return 0;
}

/* FUNCTION: sem_wait */

#include <semaphore.h>

// Waits until the value is positive, and decrements it.
int sem_wait(sem_t *sem)
{
__CPROVER_HIDE:;

#ifdef __CPROVER_CUSTOM_BITVECTOR_ANALYSIS
  __CPROVER_assert(__CPROVER_get_must(sem, "sem-init"),
                   "semaphore must be initialized");
  __CPROVER_assert(!__CPROVER_get_may(sem, "sem-destroyed"),
                   "semaphore must not be destroyed");
#endif

  __CPROVER_atomic_begin();
  __CPROVER_assume(*(int *)sem > 0);
  --*(int *)sem;
  __CPROVER_atomic_end();
  return 0;
}

/* FUNCTION: sem_timedwait */

#include <semaphore.h>

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

#ifndef __CPROVER_TIME_H_INCLUDED
#  include <time.h>
#  define __CPROVER_TIME_H_INCLUDED
#endif

__CPROVER_bool __VERIFIER_nondet___CPROVER_bool(void);

// Decrements the value if it is positive; else waits until it is, or
// fails with ETIMEDOUT (at abstime, which the model does not compare with
// any clock), or with EINVAL for an invalid abstime.
int sem_timedwait(sem_t *sem, const struct timespec *abstime)
{
__CPROVER_HIDE:;
  int result;

#ifdef __CPROVER_CUSTOM_BITVECTOR_ANALYSIS
  __CPROVER_assert(__CPROVER_get_must(sem, "sem-init"),
                   "semaphore must be initialized");
  __CPROVER_assert(!__CPROVER_get_may(sem, "sem-destroyed"),
                   "semaphore must not be destroyed");
#endif

  __CPROVER_atomic_begin();
  if(*(int *)sem > 0)
  {
    --*(int *)sem;
    result = 0;
  }
  else
    result = -1;
  __CPROVER_atomic_end();
  if(result != 0)
  {
    // POSIX: abstime need not be checked where the value is positive
    if(abstime->tv_nsec < 0 || abstime->tv_nsec >= 1000000000)
      errno = EINVAL;
    else if(__VERIFIER_nondet___CPROVER_bool())
      errno = ETIMEDOUT;
    else
    {
      __CPROVER_atomic_begin();
      __CPROVER_assume(*(int *)sem > 0);
      --*(int *)sem;
      __CPROVER_atomic_end();
      result = 0;
    }
  }
  return result;
}

/* FUNCTION: sem_trywait */

#include <semaphore.h>

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

// Decrements the value if it is positive, else fails with EAGAIN.
int sem_trywait(sem_t *sem)
{
__CPROVER_HIDE:;
  int result;

#ifdef __CPROVER_CUSTOM_BITVECTOR_ANALYSIS
  __CPROVER_assert(__CPROVER_get_must(sem, "sem-init"),
                   "semaphore must be initialized");
  __CPROVER_assert(!__CPROVER_get_may(sem, "sem-destroyed"),
                   "semaphore must not be destroyed");
#endif

  __CPROVER_atomic_begin();
  if(*(int *)sem > 0)
  {
    --*(int *)sem;
    result = 0;
  }
  else
    result = -1;
  __CPROVER_atomic_end();
  if(result != 0)
    errno = EAGAIN;
  return result;
}

/* FUNCTION: sem_post */

#include <semaphore.h>

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

// Increments the value; fails with EOVERFLOW where it is SEM_VALUE_MAX
// (INT_MAX with glibc).
int sem_post(sem_t *sem)
{
__CPROVER_HIDE:;
  int result;

#ifdef __CPROVER_CUSTOM_BITVECTOR_ANALYSIS
  __CPROVER_assert(__CPROVER_get_must(sem, "sem-init"),
                   "semaphore must be initialized");
  __CPROVER_assert(!__CPROVER_get_may(sem, "sem-destroyed"),
                   "semaphore must not be destroyed");
#endif

  __CPROVER_atomic_begin();
  if(*(int *)sem == 2147483647)
    result = -1;
  else
  {
    ++*(int *)sem;
    result = 0;
  }
  __CPROVER_atomic_end();
  if(result != 0)
    errno = EOVERFLOW;
  return result;
}

/* FUNCTION: sem_post_multiple */

#include <semaphore.h>

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

// (pthreads-win32) Adds number to the value; fails with EINVAL where
// number is not positive, and with ERANGE where the value would exceed
// SEM_VALUE_MAX.
int sem_post_multiple(sem_t *sem, int number)
{
__CPROVER_HIDE:;
  int result;

#ifdef __CPROVER_CUSTOM_BITVECTOR_ANALYSIS
  __CPROVER_assert(__CPROVER_get_must(sem, "sem-init"),
                   "semaphore must be initialized");
  __CPROVER_assert(!__CPROVER_get_may(sem, "sem-destroyed"),
                   "semaphore must not be destroyed");
#endif

  if(number <= 0)
  {
    errno = EINVAL;
    return -1;
  }
  __CPROVER_atomic_begin();
  if(*(int *)sem > 2147483647 - number)
    result = -1;
  else
  {
    *(int *)sem += number;
    result = 0;
  }
  __CPROVER_atomic_end();
  if(result != 0)
    errno = ERANGE;
  return result;
}

/* FUNCTION: sem_getvalue */

#include <semaphore.h>

// Stores the value in *sval.
int sem_getvalue(sem_t *sem, int *sval)
{
__CPROVER_HIDE:;
  int value;

#ifdef __CPROVER_CUSTOM_BITVECTOR_ANALYSIS
  __CPROVER_assert(__CPROVER_get_must(sem, "sem-init"),
                   "semaphore must be initialized");
  __CPROVER_assert(!__CPROVER_get_may(sem, "sem-destroyed"),
                   "semaphore must not be destroyed");
#endif

  __CPROVER_atomic_begin();
  value = *(int *)sem;
  __CPROVER_atomic_end();
  *sval = value;
  return 0;
}

/* FUNCTION: sem_destroy */

#include <semaphore.h>

int sem_destroy(sem_t *sem)
{
  __CPROVER_HIDE:;
  (void)sem;

  #ifdef __CPROVER_CUSTOM_BITVECTOR_ANALYSIS
  __CPROVER_assert(__CPROVER_get_must(sem, "sem-init"),
                   "semaphore must be initialized");
  __CPROVER_assert(!__CPROVER_get_may(sem, "sem-destroyed"),
                   "semaphore must not be destroyed");
  __CPROVER_set_may(sem, "sem-destroyed");
  #endif

  return 0;
}
