#include <assert.h>

struct foo
{
  int x;
};

// GCC accepts any parameters of main (with -Wmain warnings), as permitted by
// C11 5.1.2.2.1; the start-up code passes argc, argv and envp.
int main(int argc, char **argv, char **envp, struct foo *extra)
{
  assert(argv[argc] == 0);
  assert(envp != 0);
  assert(extra == 0);
  return 0;
}
