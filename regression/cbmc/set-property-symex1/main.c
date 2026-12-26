// Symbolic execution adds the unwinding assertion of this loop when it stops
// unwinding it; the results name it main.unwind.0.
int main(void)
{
  unsigned x = 0;
  for(unsigned i = 0; i < 10u; i++)
    x++;
  __CPROVER_assert(x == 10u, "x is 10");
  return 0;
}
