#include "section.h"

// This file is linked after main.c (the files are linked in the order of
// their names).

int switched;

// a tentative definition before the initialized definition with the
// attribute, as kernel/sched/fair.c has for fair_sched_class
const struct sched_class fair_sched_class;

int fair_class_selected(void)
{
  return fair_sched_class.pick_task();
}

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

static int pick_task_fair(void)
{
  return 5;
}

const struct sched_class fair_sched_class
  __attribute__((section("__fair_sched_class"))) = {pick_task_fair};
