struct S
{
  int a, b;
};

struct V
{
  int a;
  volatile int b;
};

struct W
{
  struct V v;
  int c;
};

int main(void)
{
#if defined(VOLATILE_LITERAL)
  static int x = ((volatile struct S){2, 1}).b;
#elif defined(VOLATILE_MEMBER)
  static int x = ((struct V){2, 1}).b;
#elif defined(VOLATILE_NESTED_MEMBER)
  static int x = ((struct W){{2, 1}, 3}).v.b;
#else
#  error "define one of the VOLATILE_* macros"
#endif
  return x;
}
