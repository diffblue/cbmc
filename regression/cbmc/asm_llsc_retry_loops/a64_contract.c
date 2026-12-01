// A retry loop whose output operand has no earlyclobber modifier '&': GCC may
// allocate the output to the register of an input that the next attempt
// reads, so a failed attempt has an effect even if the loop is replaced by
// its last attempt in the model.
unsigned long v = 5;

int main(void)
{
  unsigned long result, a = 2;
  unsigned int status;
  __asm__ volatile(
    "1: ldxr x5, [%2]\n"
    " add x5, x5, %3\n"
    " stxr %w1, x5, [%2]\n"
    " mov %0, x5\n"
    " cbnz %w1, 1b"
    : "=r"(result), "=&r"(status)
    : "r"(&v), "r"(a)
    : "x5", "memory");
  __CPROVER_assert(result == 7, "result without &"); // fails
  __CPROVER_assert(v == 7, "stored without &");      // fails

  // with '&', the loop is replaced by its last attempt
  v = 5;
  __asm__ volatile(
    "1: ldxr x5, [%2]\n"
    " add x5, x5, %3\n"
    " stxr %w1, x5, [%2]\n"
    " mov %0, x5\n"
    " cbnz %w1, 1b"
    : "=&r"(result), "=&r"(status)
    : "r"(&v), "r"(a)
    : "x5", "memory");
  __CPROVER_assert(result == 7, "result with &");
  __CPROVER_assert(v == 7, "stored with &");
  return 0;
}
