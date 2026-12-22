int input;
int bounded(void)
{
  int v;
  __CPROVER_assume(v < 10);
  return v;
}
int read_input(void)
{
  return input;
}
int main(void)
{
  // conservative: the assumption may end the execution while read_input
  // has not run
  int r = bounded() + read_input();
  return r;
}
