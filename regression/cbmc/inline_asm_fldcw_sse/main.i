// preprocessed input, as preprocessing for --arch x86_64 fails on hosts of
// other architectures
int main(void)
{
  unsigned short cw;
  __asm__ volatile("fnstcw %0" : "=m"(cw));
  // x87: round downwards
  cw = (unsigned short)((cw & ~0x0c00) | 0x0400);
  __asm__ volatile("fldcw %0" : : "m"(cw));
  volatile float f = 1.0f;
  float q = f / 3.0f;
  // float arithmetic uses SSE on x86-64, which still rounds to nearest
  __CPROVER_assert(q == 0x1.555554p-2f, "rounded downwards"); // fails
  return 0;
}
