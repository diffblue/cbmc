// System instructions of the AArch32 semantics: the special registers, the
// interrupt masks, and the coprocessor operations. "fails" marks properties
// that the architecture permits to be violated, so CBMC must not prove them.

unsigned x;

int main(void)
{
  unsigned r = 0, t;
  _Bool z;

  // the interrupt masks have no effect on the modeled state
  __asm__ volatile("cmp %1, %1\n cpsid i\n cpsie if"
                   : "=@cceq"(z)
                   : "r"(x)
                   : "memory");
  __CPROVER_assert(z, "cpsid and cpsie");
  // with a mode operand, cps changes the processor mode
  __asm__ volatile("cpsid i, #0x13");

  // msr of the control field keeps the flags, msr of cpsr_fc sets them
  __asm__ volatile("cmp %2, %2\n mrs %1, cpsr\n msr cpsr_c, %1"
                   : "=@cceq"(z), "=&r"(t)
                   : "r"(x)
                   : "memory");
  __CPROVER_assert(z, "msr cpsr_c");
  __asm__ volatile("cmp %1, %1\n msr cpsr_c, %2"
                   : "=@cceq"(z)
                   : "r"(x), "r"(0x10));
  __CPROVER_assert(z, "msr cpsr_c of user mode");
  __asm__ volatile(
    "mrs %0, cpsr\n bic %0, %0, #0xf0000000\n"
    " orr %0, %0, #0x40000000\n msr cpsr_fc, %0"
    : "=&r"(t), "=@cceq"(z));
  __CPROVER_assert(z, "msr cpsr_fc");
  // a statement that changes the mode must not name r8 to r14, which are
  // banked
  __asm__ volatile("mrs %0, cpsr\n msr cpsr_c, %0\n mov r8, #1"
                   : "=&r"(t)
                   :
                   : "r8");
  // other special registers are not modeled
  __asm__ volatile("mrs %0, spsr" : "=r"(r));
  __CPROVER_assert(r == 0, "mrs spsr"); // fails
  __asm__ volatile("msr spsr_c, %0" : : "r"(0));

  // the value of a coprocessor register is not modeled
  __asm__ volatile("mrc p15, 0, %0, c13, c0, 3" : "=r"(r));
  __CPROVER_assert(r == 0, "mrc"); // fails

  // CP15 barriers (DMB, DSB, ISB)
  x = 1;
  __asm__ volatile(
    "mcr p15, 0, %0, c7, c10, 5\n mcr p15, 0, %0, c7, c10, 4\n"
    " mcr p15, 0, %0, c7, c5, 4"
    :
    : "r"(0)
    : "memory");
  __CPROVER_assert(x == 1, "CP15 barriers");
  // Cleaning data caches, cleaning and invalidating them, and invalidating
  // instruction caches and branch predictors do not change memory.
  __asm__ volatile(
    "mcr p15, 0, %0, c7, c10, 1\n mcr p15, 0, %0, c7, c14, 1\n"
    " mcr p15, 0, %0, c7, c11, 1\n mcr p15, 0, %0, c7, c5, 0\n"
    " mcr p15, 0, %0, c7, c5, 6"
    :
    : "r"(&x)
    : "memory");
  __CPROVER_assert(x == 1, "cache clean");
  // Invalidating data or unified caches without cleaning them may discard
  // dirty lines, so that memory reverts to older values.
  __asm__ volatile("mcr p15, 0, %0, c7, c6, 2" : : "r"(0) : "memory");
  __CPROVER_assert(x == 1, "invalidate by set/way"); // fails
  x = 1;
  __asm__ volatile("mcr p15, 0, %0, c7, c7, 0" : : "r"(0) : "memory");
  __CPROVER_assert(x == 1, "invalidate both caches"); // fails
  x = 1;
  // other c7 operations, such as address translation, are not modeled
  __asm__ volatile("mcr p15, 0, %0, c7, c8, 0" : : "r"(0));
  // TLB maintenance does not change memory
  __asm__ volatile("mcr p15, 0, %0, c8, c7, 0" : : "r"(0) : "memory");
  __CPROVER_assert(x == 1, "TLB maintenance");
  // nor do the thread ID registers
  __asm__ volatile("mrc p15, 0, %0, c13, c0, 2\n mcr p15, 0, %0, c13, c0, 2"
                   : "=&r"(t)
                   :
                   : "memory");
  __CPROVER_assert(x == 1, "thread ID");
  // other CP15 registers, other values of opc1, and other coprocessors are
  // not modeled
  __asm__ volatile("mcr p15, 0, %0, c1, c0, 0" : : "r"(0));
  __asm__ volatile("mcr p15, 2, %0, c0, c0, 0" : : "r"(0));
  __asm__ volatile("mcr p14, 0, %0, c0, c5, 0" : : "r"(0));

  return 0;
}
