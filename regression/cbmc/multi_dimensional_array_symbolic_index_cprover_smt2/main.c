// N3220 6.5.3.2p3: successive subscript operators designate an element of a
// multidimensional array object.  The program stores 5 into a[argc % 2][0]
// and reads the same element back; argc % 2 is not a constant.
int main(int argc, char *argv[])
{
  (void)argv;
  int a[2][1];
  a[argc % 2][0] = 5;
  __CPROVER_assert(a[argc % 2][0] == 5, "stored element is read back");
  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
