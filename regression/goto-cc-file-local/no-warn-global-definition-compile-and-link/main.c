extern int foo(int);
int a_entry(void);
int main(void)
{
  __CPROVER_assert(foo(0) == 2, "global foo");
  __CPROVER_assert(a_entry() == 2, "file-local foo");
  return 0;
}
