// asm goto statements in the output of --dump-c, which is compiled again and
// checked: the jumps of the statements must be preserved, and the variable that
// selects the label in the goto program must say "no jump" when the statement
// falls through.
int nondet_int(void);

static int modeled(void)
{
  // modeled, and does not jump
  asm goto("nop" : : : : out);
  return 0;
out:
  return 1;
}

static int approximated(int c)
{
  // not modeled: may jump to zero or fall through
  asm goto("testl %0, %0; jz %l[zero]" : : "r"(c) : : zero);
  return 0;
zero:
  return 1;
}

int main(void)
{
  __CPROVER_assert(modeled() == 0, "modeled statement does not jump"); // holds
  int r = approximated(nondet_int());
  __CPROVER_assert(r == 0, "falls through"); // fails
  __CPROVER_assert(r == 1, "jumps");         // fails
  return 0;
}
