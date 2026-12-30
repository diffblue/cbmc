int main(void)
{
  // C23 6.4.5p6: the elements of a u8 string literal have type char8_t,
  // which is unsigned char; in C11 and C17 they have type char, which is
  // signed with --arch x86_64
  __CPROVER_assert(
    _Generic(u8"a"[0], unsigned char: 1, default: 0), "unsigned char");
  __CPROVER_assert(u8"\xff"[0] == 0xff, "unsigned value");

  // an array of char can be initialized with one (C23 6.7.10p15)
  char s[] = u8"\xff";
  __CPROVER_assert(sizeof(s) == 2 && s[0] == (char)0xff, "char array");
  const unsigned char *p = u8"a" "\xe9";
  __CPROVER_assert(p[1] == 0xe9 && p[2] == 0, "pointer");
  return 0;
}
