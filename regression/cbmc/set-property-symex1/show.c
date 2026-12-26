// --show-properties lists the assertions that symbolic execution may add
// together with those of the goto program.
unsigned f(unsigned n)
{
  return n == 0u ? 0u : 1u + f(n - 1u);
}
void g(int *p);
int main(void)
{
  int a = 0;
  for(unsigned i = 0; i < 10u; i++)
    a++;
  g(&a);
  __CPROVER_assert(f(3u) == 3u, "f is 3");
  return 0;
}
