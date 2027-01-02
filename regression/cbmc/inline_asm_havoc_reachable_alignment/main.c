// Inline assembly that is not modeled may move the pointers it can reach
// within the objects they point into. In an object whose members are at
// positions that are multiples of their alignment, the pointers are assumed to
// point to positions that are multiples of the alignment of their target type
// (relative to the start of the object). In an object that contains a packed
// struct or a type with a reduced alignment, any position is considered.

// arrays of structs that contain pointers, which two statements change
#define NODES(T)                                                               \
  struct T                                                                     \
  {                                                                            \
    struct T *next;                                                            \
    int data;                                                                  \
  } T##s[30];
NODES(t0)
NODES(t1)
NODES(t2)
NODES(t3)
NODES(t4)
NODES(t5)
NODES(t6)
NODES(t7)

int a[4];
int *gp = &a[0];

struct __attribute__((packed)) packed
{
  char c;
  int x;
} ps[4];
int *pp = &ps[0].x;

typedef int int2 __attribute__((aligned(2)));
struct reduced
{
  short s;
  int2 x;
} rs[4];
int2 *rp = &rs[0].x;

int main(void)
{
  t0s[0].next = &t0s[1];
  t1s[0].next = &t1s[1];
  t2s[0].next = &t2s[1];
  t3s[0].next = &t3s[1];
  t4s[0].next = &t4s[1];
  t5s[0].next = &t5s[1];
  t6s[0].next = &t6s[1];
  t7s[0].next = &t7s[1];
  asm volatile("cli" ::: "memory");
  asm volatile("cli" ::: "memory");
  __CPROVER_assert(t0s[0].next != &t0s[2], "array of structs"); // fails
  __CPROVER_assert(gp != (int *)((char *)a + 1), "misaligned"); // holds
  __CPROVER_assert(pp != &ps[1].x, "packed struct");            // fails
  __CPROVER_assert(rp != &rs[2].x, "reduced alignment");        // fails
  return 0;
}
