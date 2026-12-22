// Data in another section that refers to a label of the statement records the
// label for run-time patching or as the continuation of a fault, so that the
// statement may jump where its instructions do not show.

struct static_key
{
  int enabled;
} key;

// Linux x86 arch_static_branch_jump: the kernel patches the jmp recorded in
// __jump_table into a nop when the key is disabled (and back)
static inline __attribute__((always_inline)) _Bool
arch_static_branch_jump(struct static_key *const k, const _Bool branch)
{
  __asm__ goto("1:"
               "jmp %l[l_yes]\n\t"
               ".pushsection __jump_table,  \"aw\" \n\t"
               ".balign 8\n\t"
               ".long 1b - . \n\t"
               ".long %l[l_yes] - . \n\t"
               ".quad %c0 + %c1 - . \n\t"
               ".popsection \n\t"
               :
               : "i"(k), "i"(branch)
               :
               : l_yes);
  return 0;
l_yes:
  return 1;
}

// Linux x86 __put_user_goto: a fault of the store continues at the label
// recorded in __ex_table
static int put_user(int x, int *p)
{
  __asm__ goto("1: movl %0,%1\n"
               ".pushsection \"__ex_table\",\"a\"\n"
               ".balign 4\n"
               ".long (1b) - .\n"
               ".long (%l2) - .\n"
               ".long 3\n"
               ".popsection\n"
               :
               : "r"(x), "m"(*p)
               :
               : efault);
  return 0;
efault:
  return -14;
}

unsigned long bits[2];

// Linux x86-64 set_bit with LOCK_PREFIX: .smp_locks records the lock prefix,
// which the kernel replaces by a no-op prefix on a single processor
static inline void set_bit(long nr, volatile unsigned long *addr)
{
  __asm__ volatile(".pushsection .smp_locks,\"a\"\n"
                   ".balign 4\n"
                   ".long 671f - .\n"
                   ".popsection\n"
                   "671:"
                   "\n\tlock; "
                   "btsq %1,%0"
                   :
                   : "m"(*(volatile long *)addr), "Ir"(nr)
                   : "memory");
}

int main(void)
{
  if(!arch_static_branch_jump(&key, 0))
    __CPROVER_assert(0, "jump label disabled path");
  else
    __CPROVER_assert(0, "jump label enabled path");

  int y = 0;
  __CPROVER_assert(put_user(5, &y) == 0, "store does not fault");

  set_bit(70, bits);
  __CPROVER_assert(bits[1] == 64, "bit 70 set");

  // a discarded annotation that refers to a label
  int r;
  __asm__("999:\n\t"
          ".pushsection .discard.retpoline_safe\n\t"
          ".long 999b\n\t"
          ".popsection\n\t"
          "movl %1, %0"
          : "=r"(r)
          : "r"(7));
  __CPROVER_assert(r == 7, "discarded annotation");

  // data in another section that refers to no label
  __asm__(".pushsection .rodata\n\t"
          ".long 42\n\t"
          ".popsection\n\t"
          "movl $8, %0"
          : "=r"(r));
  __CPROVER_assert(r == 8, "data without label references");

  return 0;
}
