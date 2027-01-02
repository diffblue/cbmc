#ifdef __GNUC__
int f(void)
{
  return 1;
}

// GCC parses attribute arguments as expressions, so a string-literal argument
// may be parenthesized (binutils' ld/testsuite/ld-sframe/pr32789-1a.c)
__attribute__((section((".text.init")))) int a1(void)
{
  return 2;
}

int a2(void)
  __attribute__((__section__(((".text"
                               ".other")))));
int a2(void)
{
  return 3;
}

int g(void) __attribute__((alias(("f"))));
int h(void) __attribute__((weak, __alias__((("f")))));

// attributes that are ignored take parenthesized strings as well
__attribute__((visibility(("hidden")))) int v;
__attribute__((deprecated(("use something else")))) int d;
#endif

int main()
{
  return 0;
}
