// Inline assembly that is not modeled changes 17 arrays of 63 nodes. Each of
// the 1071 pointers has 64 candidate values (the previous values of the 63
// pointers of its type, and the start of the array), 68544 in total. Symbolic
// execution restricts pointers to their candidates only up to 65536 candidate
// values in total; the remaining pointers are assigned arbitrary values.

#define NODES(T)                                                               \
  struct T                                                                     \
  {                                                                            \
    struct T *next;                                                            \
    int data;                                                                  \
  } T##s[63];
NODES(t00)
NODES(t01)
NODES(t02)
NODES(t03)
NODES(t04)
NODES(t05)
NODES(t06)
NODES(t07)
NODES(t08)
NODES(t09)
NODES(t10)
NODES(t11)
NODES(t12)
NODES(t13)
NODES(t14)
NODES(t15)
NODES(t16)

int main(void)
{
  asm volatile("cli" ::: "memory");
  __CPROVER_assert(
    t00s[62].next == 0 || __CPROVER_same_object(t00s[62].next, t00s),
    "first array"); // holds
  __CPROVER_assert(
    t16s[0].next == 0 || __CPROVER_same_object(t16s[0].next, t16s),
    "within the bound"); // holds
  __CPROVER_assert(
    t16s[62].next == 0 || __CPROVER_same_object(t16s[62].next, t16s),
    "beyond the bound"); // fails
  return 0;
}
