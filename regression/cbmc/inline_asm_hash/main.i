// preprocessed input, as preprocessing for --arch arm64 may fail on hosts
// of other architectures
int main(void)
{
  // on ARM and AArch64, '#' introduces an immediate: the store must not be
  // lost in a comment
  int v = 0;
  int *p = &v;
  asm volatile("dmb #11; str %w1, [%0]" : : "r"(p), "r"(1) : "memory");
  __CPROVER_assert(v == 0, "v unchanged"); // fails

  // at the start of a statement, '#' starts a comment
  int w = 0;
  asm volatile("nop; # str %w1, [%0]" : : "r"(&w), "r"(1));
  __CPROVER_assert(w == 0, "w unchanged"); // holds

  return 0;
}
