// A wide character literal with more than one character has an
// implementation-defined value (C11 6.4.4.4p11).  Preprocessed input, so that
// --os and --winx64 work on any host.
int main(void)
{
  __CPROVER_assert(L'ab' == L'b', "L'ab' is the last character");
  __CPROVER_assert(L'ab' == L'a', "L'ab' is the first character");
  __CPROVER_assert(L'\x1234\x5678' == 0x5678, "the last of two escapes");
  __CPROVER_assert(L'\x1234\x5678' == 0x1234, "the first of two escapes");
  __CPROVER_assert(L'abcdefgh' == L'h', "the last of eight characters");
  __CPROVER_assert(L'abcdefgh' == L'a', "the first of eight characters");
  return 0;
}
