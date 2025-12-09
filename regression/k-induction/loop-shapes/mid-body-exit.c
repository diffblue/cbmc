// The loop head is an assignment, the loop exits from the middle of its body,
// and the jump that closes the loop is unconditional.
int main()
{
  unsigned i = 0;
L:
  i++;
  if(i == 10)
    goto E;
  goto L;
E:
  __CPROVER_assert(i == 10, "holds");
}
