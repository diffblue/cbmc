// GCC and Clang accept attributes among the declaration specifiers, also
// after a type qualifier that follows the type name, and after _Atomic(...).
#define CONCAT(a, b) a##b
#define CONCAT2(a, b) CONCAT(a, b)
#define STATIC_ASSERT(condition)                                               \
  int CONCAT2(some_array, __LINE__)[(condition) ? 1 : -1]

#ifdef __GNUC__
int const __attribute__((aligned(16))) v = 1;
STATIC_ASSERT(__alignof__(v) == 16);

unsigned long const volatile __attribute__((aligned(16))) w;
STATIC_ASSERT(__alignof__(w) == 16);

int const __attribute__((unused)) volatile __attribute__((aligned(8))) x;
STATIC_ASSERT(__alignof__(x) == 8);

_Atomic(int) __attribute__((aligned(16))) a;
STATIC_ASSERT(__alignof__(a) == 16);

const _Atomic(int) volatile __attribute__((aligned(8))) b;
STATIC_ASSERT(__alignof__(b) == 8);

_Atomic(int) const __attribute__((unused)) c = 0;

// a storage class after the attributes
int const __attribute__((aligned(16))) static s;
STATIC_ASSERT(__alignof__(s) == 16);
#endif

int main(void)
{
#ifdef __GNUC__
  int const __attribute__((unused)) local = 0;
  _Atomic(long) __attribute__((unused)) atomic_local;
#endif
  return 0;
}
