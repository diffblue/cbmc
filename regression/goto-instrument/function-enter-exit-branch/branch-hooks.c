// --function-enter enter --function-exit leave --branch b: three different
// hooks, each with a conditional jump.
int entered, left, taken, not_taken;

void enter(const char *s)
{
  if(s[0] != '\0')
    ++entered;
}

void leave(const char *s)
{
  if(s[0] != '\0')
    ++left;
}

void b(const char *s)
{
  if(s[0] == 't')
    ++taken;
  else
    ++not_taken;
}

int f(int x)
{
  // goto conversion turns this into a conditional jump to the second return
  // statement, which is not taken for x == 1
  if(x > 0)
    return 1;
  return 0;
}

int main(void)
{
  int r = f(1);
  __CPROVER_assert(r == 1, "f returns 1");
  __CPROVER_assert(entered == 2, "main and f entered");
  __CPROVER_assert(left == 1, "f left");
  __CPROVER_assert(taken == 0 && not_taken == 1, "one jump in f not taken");
  return 0;
}
