#define STATIC_ASSERT(x) _Static_assert(x, #x)
#define HAS_TYPE(e, T) __builtin_types_compatible_p(__typeof__(e), T)

static int f(void)
{
  return 1;
}

// C23 6.7.10: with "auto" and without type specifier, the type is inferred
// from the initializer. At file scope, auto does not affect the storage
// duration or linkage.
auto g = 2.5f;
STATIC_ASSERT(HAS_TYPE(g, float));
static auto h = 3L;
STATIC_ASSERT(HAS_TYPE(h, long));

int main(void)
{
  auto d = 1.5;
  STATIC_ASSERT(HAS_TYPE(d, double) && sizeof(d) == sizeof(double));

  // the type of the initializer after lvalue conversion (no qualifiers) and
  // array and function to pointer conversion; qualifiers in the declaration
  // apply
  auto s = "abc";
  STATIC_ASSERT(HAS_TYPE(s, char *));
  int arr[3] = {1, 2, 3};
  auto p = arr;
  STATIC_ASSERT(HAS_TYPE(p, int *));
  auto fp = f;
  STATIC_ASSERT(HAS_TYPE(fp, int (*)(void)));
  const int ci = 1;
  auto i = ci;
  STATIC_ASSERT(HAS_TYPE(&i, int *));
  i = 2;
  const auto c = 'x'; // a character constant has type int
  STATIC_ASSERT(HAS_TYPE(&c, const int *));

  // other storage-class specifiers, parentheses and attributes
  static auto st = 4.0;
  STATIC_ASSERT(HAS_TYPE(st, double));
  register auto r = 1u;
  STATIC_ASSERT(HAS_TYPE(r, unsigned));
  auto(paren) = 1L;
  STATIC_ASSERT(HAS_TYPE(paren, long));
  auto __attribute__((unused)) attr = (short)1;
  STATIC_ASSERT(HAS_TYPE(attr, short));
  auto aligned __attribute__((aligned(16))) = 1.0;
  STATIC_ASSERT(HAS_TYPE(aligned, double) && _Alignof(aligned) == 16);
  for(auto k = 0UL; k < 2; ++k)
  {
    STATIC_ASSERT(HAS_TYPE(k, unsigned long));
  }
  auto se = ({
    int t = i;
    t + 1L;
  });
  STATIC_ASSERT(HAS_TYPE(se, long));

  // with a type specifier, auto only specifies automatic storage duration
  auto short as = 1;
  STATIC_ASSERT(HAS_TYPE(as, short));

  return (int)d + *s + *p + fp() + i + c + (int)st + (int)r + (int)paren +
         attr + (int)aligned + (int)se + as;
}
