// Preprocessed input (no headers), so that --arch works on any host.
// C11 6.4.4.4p10 and p13: the value of '\xff' is that of a char object
// holding 0xff, which depends on the signedness of the target's char.
int main(void)
{
  char c = '\xff';
  __CPROVER_assert('\xff' == c, "the value of a char object");
  __CPROVER_assert(
    ('\xff' < 0) == ((char)-1 < 0), "the signedness of the target's char");
  __CPROVER_assert('\x80' == (char)0x80, "the value of a char object");
  __CPROVER_assert('\x7f' == 127, "a positive value");
  return 0;
}
