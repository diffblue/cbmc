// A loop formed with goto. It has two jumps back to its head; the one inside
// the body, if(i == 3) goto L, does not close the loop and its negation is not
// an exit condition.
int main()
{
  unsigned i = 0;
L:
  if(i < 3)
  {
    i++;
    if(i == 3)
      goto L;
    goto L;
  }
  __CPROVER_assert(i != 3, "must fail: loop exits with i == 3");
}
