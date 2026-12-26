int main(void)
{
  unsigned short old, new = 3 << 10;

  // fldcw uses its own operand (%1), not the first operand of the statement
  asm volatile("fstcw %0; fldcw %1" : "=m"(old) : "m"(new));
  __CPROVER_assert((old >> 10 & 3) == 0, "initial rounding mode");

  asm volatile("fstcw %0" : "=m"(old));
  __CPROVER_assert((old >> 10 & 3) == 3, "rounding mode set by fldcw");

  // the other bits of the control word (the exception masks and the
  // precision control) are not modeled: on x86 hardware, the control word
  // is 0x037f initially
  asm volatile("fnstcw %0" : "=m"(old));
  __CPROVER_assert((old >> 10 & 3) == 3, "fnstcw rounding mode");
  __CPROVER_assert((old & 0x0300) == 0, "precision control"); // fails
  asm volatile("fstcw %0" : "=m"(old));
  __CPROVER_assert((old & 0x003f) == 0, "exception masks"); // fails

  return 0;
}
