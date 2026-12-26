#ifndef SECTION_H
#define SECTION_H

struct cpumask
{
  unsigned long bits[1];
};

// As in the Linux kernel, the declarations that other files see do not have
// the section attributes that the definitions have (__read_mostly,
// __softirq_entry, __ref, __sched, __init).
extern struct cpumask __cpu_online_mask;
extern unsigned int __num_online_cpus;
void __do_softirq(void);
int __irq_alloc_descs(int irq);
extern int softirq_ran;

extern struct cpumask __cpu_possible_mask;
extern unsigned int nr_cpu_ids;
void __switch_to(void);
int arch_cpu_count(void);
extern int switched;

struct sched_class
{
  int (*pick_task)(void);
};
extern const struct sched_class fair_sched_class;
int fair_class_selected(void);

static inline unsigned int num_online_cpus(void)
{
  return __num_online_cpus;
}

#endif
