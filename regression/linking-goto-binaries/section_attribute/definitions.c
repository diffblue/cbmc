#include "section.h"

// uses before the definitions in the same file
int irq_alloc_before_definition(int irq)
{
  return __irq_alloc_descs(irq);
}

unsigned int online_before_definition(void)
{
  return num_online_cpus();
}

unsigned int __num_online_cpus SECTION(".data..read_mostly") = 1;

SECTION(".ref.text") int __irq_alloc_descs(int irq)
{
  return irq + 1;
}
