#include "section.h"

#include <assert.h>

int irq_alloc_before_definition(int irq);
unsigned int online_before_definition(void);

int main(void)
{
  // defined in a file that is linked before this one
  assert(__cpu_online_mask.bits[0] == 1);
  assert(num_online_cpus() == 1);
  assert(online_before_definition() == 1);
  __do_softirq();
  assert(softirq_ran == 1);
  assert(__irq_alloc_descs(41) == 42);
  assert(irq_alloc_before_definition(1) == 112);

  // defined in a file that is linked after this one
  assert(__cpu_possible_mask.bits[0] == 3);
  assert(nr_cpu_ids == 2);
  __switch_to();
  assert(switched == 1);
  assert(arch_cpu_count() == 2);
  assert(fair_sched_class.pick_task() == 5);
  assert(fair_class_selected() == 5);

  return 0;
}
