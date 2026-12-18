#define STATIC_ASSERT(x) _Static_assert(x, #x)
#define SAME_TYPE(e, T) __builtin_types_compatible_p(__typeof__(e), T)

double x = 1.0;
float y = 2.0f;

int main(void)
{
  // in GCC, the declared object is not in scope in its own initializer, with
  // or without a storage-class specifier
  __auto_type x = x;
  STATIC_ASSERT(SAME_TYPE(x, double));
  register __auto_type y = y;
  STATIC_ASSERT(SAME_TYPE(y, float));
  return 0;
}
