#include <assert.h>

// systemd's _alias_ macro (src/fundamental/macro.h), used with a list of
// declarators in src/systemctl/fuzz-systemctl-parse-argv.c
#define _alias_(x) typeof(x) __attribute__((alias(#x)))

static int noop(int argc, char *argv[])
{
  return argc;
}

// this is a GCC extension
#ifdef __GNUC__
int verb_a(int argc, char *argv[]);
_alias_(noop) verb_a, verb_b;
#endif

int main(int argc, char *argv[])
{
#ifdef __GNUC__
  assert(verb_a(argc, argv) == argc);
  assert(verb_b(42, argv) == 42);
#endif
  return 0;
}
