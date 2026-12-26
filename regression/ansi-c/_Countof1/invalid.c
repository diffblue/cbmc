#include <stddef.h>

extern int incomplete[];
struct s
{
  int n;
  int flexible[];
};

#if defined(POINTER)
size_t f(int *p)
{
  return _Countof(p);
}
#elif defined(PARAMETER)
size_t f(int a[5])
{
  // the parameter has pointer type
  return _Countof(a);
}
#elif defined(NOT_AN_ARRAY)
size_t f(void)
{
  return _Countof(int);
}
#elif defined(INCOMPLETE)
size_t f(void)
{
  return _Countof(incomplete);
}
#elif defined(INCOMPLETE_TYPE_NAME)
size_t f(void)
{
  return _Countof(int[]);
}
#elif defined(FLEXIBLE_ARRAY_MEMBER)
size_t f(struct s *s)
{
  return _Countof(s->flexible);
}
#endif
