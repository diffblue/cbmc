#include "section.h"

// This file is linked before main.c (the files are linked in the order of
// their names).

int softirq_ran;

static int hugepage_init_sysfs(void);
static int hugepage_count;

// uses before the definitions in the same file
int irq_alloc_before_definition(int irq)
{
  return __irq_alloc_descs(irq) + hugepage_init_sysfs() + hugepage_count;
}

unsigned int online_before_definition(void)
{
  return num_online_cpus();
}

struct cpumask __cpu_online_mask
  __attribute__((section(".data..read_mostly"))) = {{1}};
unsigned int __num_online_cpus __attribute__((section(".data..read_mostly"))) =
  1;

__attribute__((section(".softirqentry.text"))) void __do_softirq(void)
{
  softirq_ran = 1;
}

__attribute__((section(".ref.text"))) __attribute__((noinline)) int
__irq_alloc_descs(int irq)
{
  return irq + 1;
}

// static ones, with forward declarations that do not have the attribute
__attribute__((section(".init.text"))) static int hugepage_init_sysfs(void)
{
  return 10;
}

static int hugepage_count __attribute__((section(".data..read_mostly"))) = 100;
