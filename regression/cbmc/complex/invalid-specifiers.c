// GCC and Clang reject these combinations of type specifiers.
#ifdef BOOL
_Complex _Bool b;
#endif
#ifdef PROPER_BOOL
_Complex __CPROVER_bool p;
#endif
#ifdef LONG_LONG_LONG
long _Complex long long l;
#endif

int main(void)
{
  return 0;
}
