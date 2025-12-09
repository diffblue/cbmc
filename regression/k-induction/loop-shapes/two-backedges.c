// A loop formed with goto whose closing jump is conditional, with a second
// jump back to the loop head in its body. The loop exits with i == 3.
int main()
{
  unsigned i = 1;
L:
  i++;
  if(i == 2)
    goto L;
  if(i > 100)
    goto L;
  __CPROVER_assert(i != 2, "holds: the loop exits with i == 3");
}
