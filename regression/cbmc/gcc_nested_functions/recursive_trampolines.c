// Like GCC's trampolines, the address of a nested function that uses local
// variables of the enclosing function is specific to the activation of the
// enclosing function in which it was taken.
typedef int (*fp_t)(void);
fp_t first;

int outer(int n)
{
  int x = n;

  int get(void)
  {
    return x;
  }

  fp_t p = get, q = &get;
  __CPROVER_assert(p == q, "same activation, same pointer");

  if(n == 0)
  {
    __CPROVER_assert(p != first, "different activations, different pointers");
    __CPROVER_assert(first() == 1, "pointer of the outer activation");
    __CPROVER_assert(p() == 0 && get() == 0, "inner activation");
    return get();
  }

  first = p;
  return outer(n - 1);
}

int main(void)
{
  __CPROVER_assert(outer(1) == 0, "result");
  return 0;
}
