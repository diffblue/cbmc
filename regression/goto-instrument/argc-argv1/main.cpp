// N5008 [basic.start.main]/2: main may take (int, char **); if argc is
// nonzero, argv[0] through argv[argc - 1] point to null-terminated strings.
// --model-argc-argv models them for a C++ main as for a C one.
#include <cassert>

int main(int argc, char *argv[])
{
  if(argc >= 2)
  {
    assert(argv[1] != 0);
    // we can access at least one character (might be a string-terminating
    // zero)
    char first_char = *argv[1];
    (void)first_char;
  }

  return 0;
}
