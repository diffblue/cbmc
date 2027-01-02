int main(void)
{
#if defined(MULTI_CHARACTER)
  return u8'ab';
#elif defined(MULTI_BYTE)
  return u8'é';
#elif defined(UNIVERSAL_CHARACTER_NAME)
  return u8'\u00e9';
#elif defined(OCTAL_ESCAPE_SEQUENCE)
  // an octal escape sequence has at most three digits: \123 followed by 4
  return u8'\1234';
#elif defined(HEXADECIMAL_ESCAPE_SEQUENCE)
  // \x must be followed by at least one hexadecimal digit
  return u8'\x';
#elif defined(INCOMPLETE_UNIVERSAL_CHARACTER_NAME)
  // \u must be followed by exactly four hexadecimal digits
  return u8'\u0';
#endif
}
