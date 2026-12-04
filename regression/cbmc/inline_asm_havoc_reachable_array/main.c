// Inline assembly that is not modeled may change each of the 4096 pointers in
// a two-dimensional array of static lifetime. Symbolic execution assigns them
// one by one, and must not expand the whole array for each of them.
int x;
int *a[64][64];

int main(void)
{
  a[0][0] = &x;
  asm volatile("cli" ::: "memory");
  __CPROVER_assert(a[1][1] == 0, "element changed");        // fails
  __CPROVER_assert(a[0][0] == &x, "first element changed"); // fails
  return 0;
}
