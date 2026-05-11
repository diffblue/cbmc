// a file-local foo, which is mangled to __CPROVER_file_local_a_c_foo
static int foo(int x)
{
  return x + 1;
}
int a_entry(void)
{
  return foo(1);
}
