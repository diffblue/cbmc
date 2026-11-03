#include <assert.h>

int add(int a, int b)
{
  return a + b;
}

struct fn
{
  int (*f)(int, int);
  int b;
};

#ifdef PADDED_STRUCT_FIRST
// a struct with padding that is as wide as the byte array below
struct padded
{
  unsigned char c;
  long long x;
};
#  define BUFFER_SIZE sizeof(struct padded)
#elif !defined(BUFFER_SIZE)
#  define BUFFER_SIZE 24
#endif

// a union whose only member is a byte array, as libc++'s
// aligned_storage<N>::type, used as storage for another object
union buffer
{
#ifdef PADDED_STRUCT_FIRST
  // declared first, but the byte array is read
  struct padded first;
#endif
  unsigned char data[BUFFER_SIZE];
};

int call(struct fn *self, int *x)
{
  return self->f(*x, self->b);
}

// call's address is taken, so it is a possible target of self->f
int (*taken)(struct fn *, int *) = call;

int main()
{
  union buffer buf;
  struct fn *p = (struct fn *)&buf;
  p->f = add;
  p->b = 10;
  int x = 4;
  assert(call(p, &x) == 14);
  assert(call(p, &x) == 15);
  return 0;
}
