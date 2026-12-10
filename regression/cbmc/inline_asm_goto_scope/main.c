// asm goto statements that leave a block with local variables, jumping
// forwards and backwards. Whether they jump depends on a nondeterministic
// value, so they may jump to their label or fall through, whether or not
// their instructions are modeled.
int nondet_int(void);

int *q;

static int forward(void)
{
  int r = 0;
  {
    int c = nondet_int();
    int y = 5;
    int *p = &y;
    q = p;
    asm goto("testl %0, %0; jz %l[out]" : : "r"(c), "r"(p) : : out);
    r = 1;
  }
  return r;
out:
  __CPROVER_assert(r == 0, "forward: jumped before r = 1"); // holds
  // the jump has left the block, which ends the lifetime of y
  r = *q; // fails: dead object
  return 2;
}

static int backward(void)
{
  int n = 0;
again:
{
  int z = nondet_int();
  ++n;
  if(n < 3)
    asm goto("testl %0, %0; jnz %l[again]" : : "r"(z) : : again);
}
  return n;
}

int main(void)
{
  int r = forward();
  __CPROVER_assert(r != 1, "forward: falls through");            // fails
  __CPROVER_assert(r != 2, "forward: jumps out of the block");   // fails
  __CPROVER_assert(r == 1 || r == 2, "forward: one of the two"); // holds

  int n = backward();
  __CPROVER_assert(n != 1, "backward: falls through");           // fails
  __CPROVER_assert(n != 3, "backward: jumps back twice");        // fails
  __CPROVER_assert(n >= 1 && n <= 3, "backward: at most twice"); // holds
  return 0;
}
