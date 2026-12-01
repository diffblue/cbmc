#include "section.h"

#include <assert.h>

int irq_alloc_before_definition(int irq);
unsigned int online_before_definition(void);

int main(void)
{
  assert(num_online_cpus() == 1);
  assert(online_before_definition() == 1);
  assert(__irq_alloc_descs(41) == 42);
  assert(irq_alloc_before_definition(1) == 2);
  return 0;
}
