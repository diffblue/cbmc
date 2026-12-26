// A function that DFCC does not instrument (through its `__VERIFIER` prefix).
// The write through a pointer loaded from memory makes its summary unknown,
// so the inference inlines its body. The inference does not see the write of
// `__CPROVER_havoc_slice` in the inlined body, but the summary does.
void __VERIFIER_write(int *p, int **pp)
{
  __CPROVER_havoc_slice(p, sizeof(int));
  **pp = 1;
}

int main()
{
  int y = 1;
  int w = 1;
  int *q = &w;

  // The write happens in a later iteration than the first, so that the
  // assertion after the loop only fails if the loop havocs y.
  for(int i = 0; i < 10; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 10)
    // clang-format on
    {
      if(i == 5)
        __VERIFIER_write(&y, &q);
    }
  __CPROVER_assert(y == 1, "y havocked through a parameter");
  return 0;
}
