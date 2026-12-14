// Visual Studio's /J, and --unsigned-char, make char unsigned and
// define _CHAR_UNSIGNED, which Windows' limits.h uses
int main(void)
{
#ifdef _CHAR_UNSIGNED
  __CPROVER_assert((char)-1 > 0, "_CHAR_UNSIGNED and unsigned char");
#else
  __CPROVER_assert((char)-1 < 0, "no _CHAR_UNSIGNED and signed char");
#endif
}
