// In MSVC-style blocks (and asm blocks in braces), ';' starts a comment that
// extends to the end of the line, as in MASM: it does not separate
// instructions.
int main(void)
{
  int x = 0;
  // the comment names x and an instruction that is not modeled
  __asm { mfence ; mov x, 1 }
  __CPROVER_assert(x == 0, "x unchanged");

  int y = 0;
  // the comment ends at the end of the line
  __asm {
    mfence ; a comment
    mov y, 1
  }
  __CPROVER_assert(y == 0, "y unchanged"); // fails

  return 0;
}
