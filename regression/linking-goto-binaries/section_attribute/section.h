#ifndef SECTION_H
#define SECTION_H

#ifdef __GNUC__
#  define SECTION(name) __attribute__((section(name)))
#else
#  define SECTION(name)
#endif

// As in the Linux kernel, the declarations that other files see do not have
// the section attributes that the definitions have (__read_mostly, __ref).
extern unsigned int __num_online_cpus;
int __irq_alloc_descs(int irq);

static inline unsigned int num_online_cpus(void)
{
  return __num_online_cpus;
}

#endif
