#include <stdlib.h>

int x;

int quit(void)
{
  exit(0);
}

int main(void)
{
  // reading x can neither fail nor change the state, so it does not matter
  // whether it happens before the execution ends
  return quit() + x;
}
