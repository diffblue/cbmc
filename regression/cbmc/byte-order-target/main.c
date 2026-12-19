int main(void)
{
  // the byte order of the target that --arch selects, not that of the
  // host whose compiler preprocesses the file
#if __BYTE_ORDER__ != __ORDER_BIG_ENDIAN__
  __CPROVER_assert(0, "__BYTE_ORDER__ is that of the target");
#endif
#if __FLOAT_WORD_ORDER__ != __ORDER_BIG_ENDIAN__
  __CPROVER_assert(0, "__FLOAT_WORD_ORDER__ is that of the target");
#endif
  return 0;
}
