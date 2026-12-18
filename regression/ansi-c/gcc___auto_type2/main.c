#define STATIC_ASSERT(x) _Static_assert(x, #x)
#define SAME_TYPE(e, T) __builtin_types_compatible_p(__typeof__(e), T)

static int f(void)
{
  return 1;
}

#ifdef __GNUC__
// at file scope
__auto_type g = 2.5f;
STATIC_ASSERT(SAME_TYPE(g, float));
#endif

int main(void)
{
#ifdef __GNUC__
  // As in GCC, the type is that of the initializer after lvalue conversion,
  // which removes qualifiers (also _Atomic), and array to pointer and function
  // to pointer conversion.
  __auto_type s = "abc";
  STATIC_ASSERT(SAME_TYPE(s, char *));
  STATIC_ASSERT(sizeof(s) == sizeof(char *));

  int arr[3] = {1, 2, 3};
  __auto_type p = arr;
  STATIC_ASSERT(SAME_TYPE(p, int *));
  const char carr[2] = {'a', 'b'};
  __auto_type cp = carr;
  STATIC_ASSERT(SAME_TYPE(cp, const char *));

  __auto_type fp = f;
  STATIC_ASSERT(SAME_TYPE(fp, int (*)(void)));

  const int ci = 1;
  __auto_type i = ci;
  STATIC_ASSERT(SAME_TYPE(&i, int *));
  i = 2;
  volatile int vi = 1;
  __auto_type j = vi;
  STATIC_ASSERT(SAME_TYPE(&j, int *));
  _Atomic int ai = 1;
  __auto_type k = ai;
  STATIC_ASSERT(SAME_TYPE(&k, int *));

  // Qualifiers in the declaration apply to the inferred type.
  const __auto_type cd = 1.5;
  STATIC_ASSERT(SAME_TYPE(&cd, const double *));

  // Attributes after the identifier apply to the object.
  __auto_type al __attribute__((aligned(16))) = 1.0;
  STATIC_ASSERT(_Alignof(al) == 16 && sizeof(al) == sizeof(double));

  // The result of a comparison or logical operator has type int.
  __auto_type cmp = i < j;
  STATIC_ASSERT(SAME_TYPE(cmp, int));
  __auto_type neg = !i;
  STATIC_ASSERT(SAME_TYPE(neg, int));

  // The initializer is type checked once, also when it declares objects.
  __auto_type se = ({
    int t = i;
    t + 1;
  });
  STATIC_ASSERT(SAME_TYPE(se, int));

  return s[0] + *p + *cp + fp() + i + j + k + (int)cd + (int)al + cmp + neg +
         se;
#else
  return 0;
#endif
}
