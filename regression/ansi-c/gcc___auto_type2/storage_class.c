#define STATIC_ASSERT(x) _Static_assert(x, #x)
#define SAME_TYPE(e, T) __builtin_types_compatible_p(__typeof__(e), T)

// storage-class specifiers, qualifiers and attributes in any order around
// __auto_type, as for any type specifier
static __auto_type g = 1L;
STATIC_ASSERT(SAME_TYPE(&g, long *));

int main(void)
{
  static __auto_type s = 1.5f;
  STATIC_ASSERT(SAME_TYPE(&s, float *));
  register __auto_type r = 2u;
  STATIC_ASSERT(SAME_TYPE(r, unsigned));
  static _Thread_local __auto_type t = (short)3;
  STATIC_ASSERT(SAME_TYPE(&t, short *));
  __attribute__((unused)) __auto_type a = 4;
  STATIC_ASSERT(SAME_TYPE(&a, int *));
  __auto_type const c = 5;
  STATIC_ASSERT(SAME_TYPE(&c, const int *));
  __auto_type static sc = 6.0;
  STATIC_ASSERT(SAME_TYPE(&sc, double *));
  static const __auto_type scq = 7;
  STATIC_ASSERT(SAME_TYPE(&scq, const int *));
  return (int)g + (int)s + (int)r + t + a + c + (int)sc + scq;
}
