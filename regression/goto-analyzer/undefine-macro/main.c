// Each assertion fails if and only if its macro is defined
int main()
{
#ifdef FOO
  __CPROVER_assert(0, "FOO is defined");
#endif
#ifdef BAR
  __CPROVER_assert(0, "BAR is defined");
#endif
#ifdef __CPROVER__
  __CPROVER_assert(0, "__CPROVER__ is defined");
#endif
}
