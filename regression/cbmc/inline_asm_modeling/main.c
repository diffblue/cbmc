// Each statement below is processed independently by the remove_asm pass.
// This test pins the documented translation of each statement (see
// doc/cprover-manual/modeling-inline-asm.md) via the goto program shown by
// --show-goto-functions.
int main(void)
{
  unsigned short cw = 0;

  // x86 fences: calls of the __asm_* fence helpers
  asm volatile("mfence");
  asm volatile("lfence");
  asm volatile("sfence");

  // ARM barriers: dmb/dsb are full fences unless the option restricts them
  // to loads (ld) or stores (st); a dsb with a st option also orders stores
  // before later loads; isb is an empty fence
  asm volatile("dmb");
  asm volatile("dsb sy");
  asm volatile("dmb ish" ::: "memory");
  asm volatile("dmb ishld");
  asm volatile("dsb ishld");
  asm volatile("dmb ishst");
  asm volatile("dsb ishst");
  asm volatile("isb");

  // Power barriers: sync is a full fence, lwsync does not order stores
  // before later loads, eieio orders stores, isync is an empty fence
  asm volatile("sync");
  asm volatile("hwsync");
  asm volatile("lwsync");
  asm volatile("eieio");
  asm volatile("isync");

  // instructions without effect on the C program state
  asm volatile("nop");
  asm volatile("pause");
  asm volatile("yield");

  // x86 FP control word: writes/reads __CPROVER_rounding_mode via the operand
  asm volatile("fstcw %0" : "=m"(cw));
  asm volatile("fldcw %0" : : "m"(cw));

  return 0;
}
