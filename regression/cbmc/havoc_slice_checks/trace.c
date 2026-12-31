// Building the trace for the second assertion calls `get` on the void-typed
// symex::invalid_object, which back-ends must return unchanged.
int main()
{
  int *null_ptr = 0;
  __CPROVER_havoc_slice(null_ptr, 1);

  int a[4];
  __CPROVER_havoc_slice(&a[2], 3 * sizeof(*a));
}
