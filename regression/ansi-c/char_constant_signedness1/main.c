// C11 6.4.4.4p10 and p13: the value of a character constant is that of a
// char object holding the byte: '\xff' is -1 where char is signed and 255
// where it is unsigned. This depends on the target, not on the host.
#ifdef __CHAR_UNSIGNED__
_Static_assert('\xff' == 255, "unsigned char");
_Static_assert('\200' == 128, "unsigned char");
#else
_Static_assert('\xff' == -1, "signed char");
_Static_assert('\200' == -128, "signed char");
#endif
_Static_assert('\xff' == (char)0xff, "the value of a char object");
_Static_assert(('\xff' < 0) == ((char)-1 < 0), "the signedness of char");
_Static_assert('\x7f' == 127, "a positive value");
_Static_assert(sizeof('\xff') == sizeof(int), "type int");

int main(void)
{
  char c = '\xff';
  return c != '\xff';
}
