#include <stdlib.h>

volatile int device;

int quit(void)
{
  exit(0);
}

int main(void)
{
  // in the order that reads device first, the volatile access happens before
  // the execution ends; in the other order it does not happen
  return quit() + device;
}
