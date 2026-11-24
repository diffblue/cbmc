// Vectors are aligned to their size, up to a limit that some ABIs set
#if defined(__aarch64__) || defined(__APPLE__)
#  define MAX_VECTOR_ALIGNMENT 16
#elif defined(__arm__)
#  define MAX_VECTOR_ALIGNMENT 8
#else
#  define MAX_VECTOR_ALIGNMENT 32
#endif
#define VECTOR_ALIGNMENT(size)                                                 \
  ((size) < MAX_VECTOR_ALIGNMENT ? (size) : MAX_VECTOR_ALIGNMENT)

typedef float v4f __attribute__((vector_size(16)));
typedef int v2i __attribute__((vector_size(8)));
typedef char v32c __attribute__((vector_size(32)));

#define OFFSET_IN_STRUCT(T)                                                    \
  __builtin_offsetof(                                                          \
    struct {                                                                   \
      char c;                                                                  \
      T m;                                                                     \
    },                                                                         \
    m)

_Static_assert(OFFSET_IN_STRUCT(v2i) == VECTOR_ALIGNMENT(8), "");
_Static_assert(OFFSET_IN_STRUCT(v4f) == VECTOR_ALIGNMENT(16), "");
_Static_assert(OFFSET_IN_STRUCT(v32c) == VECTOR_ALIGNMENT(32), "");
_Static_assert(_Alignof(v4f) == VECTOR_ALIGNMENT(16), "");
_Static_assert(__alignof__(v4f) == VECTOR_ALIGNMENT(16), "");

struct S
{
  char c;
  v4f v;
  int i;
};
_Static_assert(
  __builtin_offsetof(struct S, i) == VECTOR_ALIGNMENT(16) + 16,
  "");
_Static_assert(sizeof(struct S) == 2 * VECTOR_ALIGNMENT(16) + 16, "");

int main()
{
  return 0;
}
