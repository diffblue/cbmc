long double __builtin_nansl(const char *);
long double __builtin_nanl(const char *);
int __issignalingl(long double);

int main()
{
  // A call with a string literal as argument is evaluated during
  // translation; these are evaluated by the library model.
  const char *empty = "";
  const char *payload = "0x123";
  long double ld = __builtin_nansl(empty);
  __CPROVER_assert(__CPROVER_isnanld(ld), "__builtin_nansl returns a NaN");
  __CPROVER_assert(__issignalingl(ld), "the NaN is signalling");
  __CPROVER_assert(!__CPROVER_signld(ld), "the NaN is positive");
  long double p = __builtin_nansl(payload);
  __CPROVER_assert(
    __issignalingl(p) && !__CPROVER_signld(p), "with a payload as well");
  return 0;
}
