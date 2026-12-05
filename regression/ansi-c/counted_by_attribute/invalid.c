// Uses of the counted_by attribute and of __builtin_counted_by_ref that GCC
// 15 rejects.
struct s
{
  int n;
  float f;
#ifdef NOT_FLEXIBLE
  char fixed[4] __attribute__((counted_by(n)));
#endif
#ifdef NO_SUCH_MEMBER
  char arr[] __attribute__((counted_by(m)));
#elif defined(NOT_INTEGER)
  char arr[] __attribute__((counted_by(f)));
#else
  char arr[] __attribute__((counted_by(n)));
#endif
};

#ifdef NOT_ARRAY
void *f(struct s *p)
{
  return __builtin_counted_by_ref(p->n);
}
#endif
