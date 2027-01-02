// The .desc file selects a big-endian target and defines __BYTE_ORDER__ as
// little-endian on the command line.
int main(void)
{
#if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
  __CPROVER_assert(0, "the user's -D__BYTE_ORDER__ takes precedence");
#endif
  return 0;
}
