#include <errno.h>
#include <pwd.h>

// errno and the result of getpwnam are objects of the C library model whose
// names start with __CPROVER_, but they are memory that the program can
// access: a statement that may access arbitrary memory may change them, for
// example by calling a function that sets errno.
int main(void)
{
  errno = 0;
  struct passwd *pw = getpwnam("root");
  __CPROVER_assume(pw != 0);
  unsigned uid = pw->pw_uid;

  int r;
  __asm__ volatile("nonexistent_instruction %0" : "=r"(r));
  __CPROVER_assert(errno == 0, "errno unchanged by operands only");
  __CPROVER_assert(pw->pw_uid == uid, "passwd unchanged by operands only");

  __asm__ volatile("nonexistent_instruction" ::: "memory");
  __CPROVER_assert(errno == 0, "errno unchanged");         // fails
  __CPROVER_assert(pw->pw_uid == uid, "passwd unchanged"); // fails

  return 0;
}
