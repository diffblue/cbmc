// N5008 [basic.scope.param]/1.2: a function's parameters are in scope in its
// trailing return type, so a lambda's `-> decltype(__s)` may name its own
// parameter, and the closure's operator() has the resolved return type.
// Reduced from a preprocessed libc++ <string>.
extern "C" void __CPROVER_assert(bool, const char *);
int main()
{
  auto f = [](int __s) -> decltype(__s) { return __s + 1; };
  __CPROVER_assert(f(41) == 42, "lambda trailing decltype");
  return 0;
}
