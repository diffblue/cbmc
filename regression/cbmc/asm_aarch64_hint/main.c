// hint #imm is a no-op only for the hints that leave the registers unchanged.
// The pointer authentication hints write x16, x17, or x30, and chkfeat
// (hint #40) writes x16. "fails" marks properties that the architecture
// permits to be violated, so CBMC must not prove them.
int main(void)
{
  unsigned long in = 0x0000aaaabbbbccccul, out;

  // pacia1716 signs x17 with the modifier in x16
  __asm__ volatile("mov x17, %1\n mov x16, #0\n hint #8\n mov %0, x17"
                   : "=r"(out)
                   : "r"(in)
                   : "x16", "x17");
  __CPROVER_assert(out == in, "pacia1716 leaves x17 unchanged"); // fails

  // pacib1716, with the hint number in an operand
  __asm__ volatile("mov x17, %1\n mov x16, #0\n hint %2\n mov %0, x17"
                   : "=r"(out)
                   : "r"(in), "i"(10)
                   : "x16", "x17");
  __CPROVER_assert(out == in, "pacib1716 leaves x17 unchanged"); // fails

  // xpaclri removes the authentication code from x30
  __asm__ volatile("mov x30, %1\n hint #7\n mov %0, x30"
                   : "=r"(out)
                   : "r"(0x00ff000000001234ul)
                   : "x30");
  __CPROVER_assert(out == 0x00ff000000001234ul, "xpaclri"); // fails

  // chkfeat x16 clears the bits of the enabled features
  __asm__ volatile("mov x16, #1\n hint #40\n mov %0, x16"
                   : "=r"(out)
                   :
                   : "x16");
  __CPROVER_assert(out == 1, "chkfeat leaves x16 unchanged"); // fails

  // nop, csdb, bti c, bti jc
  __asm__ volatile("mov %0, %1\n hint #0\n hint #20\n hint #34\n hint #0x26"
                   : "=r"(out)
                   : "r"(in));
  __CPROVER_assert(out == in, "hints without effect");

  return 0;
}
