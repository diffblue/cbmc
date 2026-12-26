// goto-instrument 6.10.0 and earlier named the marker of DFCC-instrumented
// binaries __dfcc_instrumented_functions; this global stands in for it.
int __dfcc_instrumented_functions;

int foo(int *x) __CPROVER_assigns(*x) __CPROVER_ensures(*x == 42)
{
  *x = 42;
  return 0;
}

int main(void)
{
  int v;
  foo(&v);
  return 0;
}
