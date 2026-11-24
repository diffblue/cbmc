#include <assert.h>

extern int counter, destroyed;
void use_int(void);
void use_void(void);

int main(void)
{
  use_int();
  use_void();
  assert(counter == 1);
  assert(destroyed == 1);
  return 0;
}
