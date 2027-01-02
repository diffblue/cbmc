#include <assert.h>

// This file is linked first. supp.c defines an object and a function with the
// same names as the file-local ones here, so that linking renames symbols of
// the program linked so far: in its symbol table and in its functions.
static int counter = 1;

static int value(void)
{
  return 10;
}

// initializers that refer to renamed symbols
int *counter_address = &counter;
int (*value_address)(void) = value;

int supp_counter(void);
int supp_value(void);

int main(void)
{
  assert(counter == 1);
  assert(value() == 10);
  assert(*counter_address == 1);
  assert(value_address() == 10);
  assert(supp_counter() == 2);
  assert(supp_value() == 20);
  return 0;
}
