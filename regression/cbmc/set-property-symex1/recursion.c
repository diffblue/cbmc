// Symbolic execution adds the recursion unwinding assertion of f when it stops
// unwinding the recursion; the results name it f.recursion.
unsigned f(unsigned n)
{
  if(n == 0u)
    return 0u;
  return 1u + f(n - 1u);
}
int main(void)
{
  unsigned r = f(5u);
  __CPROVER_assert(r == 5u, "r is 5");
  return 0;
}
