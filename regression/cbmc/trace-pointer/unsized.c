int main()
{
  char a[3];
  // pointers to an array of unknown size, which has no size
  char(*start)[] = (char(*)[])a;
  char(*middle)[] = (char(*)[])(a + 1);
  __CPROVER_assert(0, "show the trace");
  return 0;
}
