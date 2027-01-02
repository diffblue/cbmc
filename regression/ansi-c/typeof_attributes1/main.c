// GCC's packed and aligned attributes apply to a type given by typeof just
// like to any other type (as long as they are part of the declaration
// specifiers).
#ifdef __GNUC__
static typeof(int) __attribute__((aligned(16))) v1;
__attribute__((aligned(16))) typeof(int) v2;
typeof(int) const __attribute__((aligned(16))) v3 = 1;
typeof(int) static __attribute__((aligned(16))) v4;
static __typeof__(v1) __attribute__((aligned(32))) v5;

struct packed_member
{
  char c;
  __attribute__((packed)) typeof(int) i;
};

_Static_assert(__alignof__(v1) == 16, "aligned(16) static typeof(int)");
_Static_assert(__alignof__(v2) == 16, "aligned(16) typeof(int)");
_Static_assert(__alignof__(v3) == 16, "typeof(int) const aligned(16)");
_Static_assert(__alignof__(v4) == 16, "typeof(int) static aligned(16)");
_Static_assert(__alignof__(v5) == 32, "aligned(32) typeof(v1)");
_Static_assert(sizeof(struct packed_member) == 5, "packed typeof(int)");
#endif

int main(void)
{
  return 0;
}
