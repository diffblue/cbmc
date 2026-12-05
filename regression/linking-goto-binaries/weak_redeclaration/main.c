#include <assert.h>

#ifdef __GNUC__
// The weak attribute of a declaration that follows a non-weak declaration
// makes the symbol weak, as in the Linux kernel's init/version.c:
//   extern const char linux_banner[];   (from a header)
//   const char linux_banner[] __weak;
//   const char linux_banner[] = "...";  (from version-timestamp.c)
// The strong definitions in other.c take precedence when linking.
extern const char banner[];
const char banner[] __attribute__((weak));
const char banner[] = "weak";

extern int counter;
extern int counter __attribute__((weak));
int counter = 1;

int which(void);
int which(void) __attribute__((weak));
int which(void)
{
  return 1;
}

// weak after the definition
int late = 1;
extern int late __attribute__((weak));
#endif

int main(void)
{
#ifdef __GNUC__
  assert(banner[0] == 's' && banner[1] == 't');
  assert(counter == 2);
  assert(which() == 2);
  assert(late == 2);
#endif
  return 0;
}
