#define MODNAME gpio_mvebu
#include "info.h"

// another object with the same value as a.c's
const char *b(void)
{
  return modinfo;
}

static int unreferenced __attribute__((used)) = 42;
