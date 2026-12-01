#include "section.h"

// This file is linked after main.c (the files are linked in the order of
// their names).

int switched;

struct cpumask __cpu_possible_mask
  __attribute__((section(".data..ro_after_init"))) = {{3}};
unsigned int nr_cpu_ids __attribute__((section(".data..read_mostly"))) = 2;

__attribute__((section(".sched.text"))) void __switch_to(void)
{
  switched = 1;
}

__attribute__((section(".init.text"))) __attribute__((__cold__)) int
arch_cpu_count(void)
{
  return 2;
}
