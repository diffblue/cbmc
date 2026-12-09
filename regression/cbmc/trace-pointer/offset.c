int main()
{
  int a[4];
  // byte 1 of a[1]
  char *in_element = (char *)a + 5;
  // bytes 2 to 5 of a, which span a[0] and a[1]
  int *across_elements = (int *)((char *)a + 2);
  __CPROVER_assert(0, "show the trace");
  return 0;
}
