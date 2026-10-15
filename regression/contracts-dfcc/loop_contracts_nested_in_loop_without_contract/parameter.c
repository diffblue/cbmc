int g;

unsigned foo(unsigned n, unsigned m)
  // clang-format off
  __CPROVER_requires(n <= 3)
  __CPROVER_assigns(g)
  __CPROVER_ensures(__CPROVER_return_value == n)
// clang-format on
{
  unsigned r = 0;
  unsigned i;
  // This loop has no contract and is therefore skipped (not abstracted).
  for(unsigned j = 0; j < 2; j++)
  {
    unsigned x = 0;
    i = 0;
    // A loop with a contract nested in a loop without a contract: the
    // parameter `m` that it assigns must be tracked in the function's write
    // set, like the locals `i` and `x`.
    while(i < n)
      // clang-format off
      __CPROVER_assigns(i, x, m, g)
      __CPROVER_loop_invariant(i <= n && x == i)
      __CPROVER_decreases(n - i)
      // clang-format on
      {
        x++;
        i++;
        m = x;
        g = x;
      }
    r = x;
  }
  return r;
}

int main()
{
  unsigned n;
  unsigned m;
  foo(n, m);
  return 0;
}
