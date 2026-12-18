int main(void)
{
#if defined(MULTI_CHARACTER)
  return u8'ab';
#elif defined(MULTI_BYTE)
  return u8'é';
#elif defined(UNIVERSAL_CHARACTER_NAME)
  return u8'\u00e9';
#endif
}
