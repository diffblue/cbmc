// A u or U character literal with more than one character has an
// implementation-defined value (C11 6.4.4.4p11).  Preprocessed input, so that
// --os and --winx64 work on any host.
int main(void)
{
  __CPROVER_assert(u'ab' == u'b', "u'ab' is the last character");
  __CPROVER_assert(U'ab' == U'b', "U'ab' is the last character");
  __CPROVER_assert(u'\x1234\x5678' == 0x5678, "the last of two u escapes");
  __CPROVER_assert(U'\x12345\x6789a' == 0x6789a, "the last of two U escapes");
  return 0;
}
