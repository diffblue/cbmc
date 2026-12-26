#include <stddef.h>

// C23 6.7.2.3 permits redefining a structure or union in the same scope with
// the same content (N3037). elfutils' backends/aarch64_initreg.c gets struct
// iovec from glibc's <bits/types/struct_iovec.h> and from <linux/uio.h>, which
// use size_t and __kernel_size_t as type of iov_len.
typedef unsigned long size_type;
typedef unsigned long kernel_size_type;

struct iovec
{
  void *iov_base;
  size_type iov_len;
};

struct iovec
{
  void *iov_base;
#ifdef DIFFERENT_TYPE
  unsigned short iov_len;
#else
  kernel_size_type iov_len;
#endif
};

union u
{
  int i;
  struct iovec v;
};

union u
{
  int i;
  struct iovec v;
};

struct list
{
  struct list *next;
  int value : 3;
  const char *name;
  int (*callback)(int argument);
};

struct list;

struct list
{
  struct list *next;
  int value : 3;
#ifdef DIFFERENT_QUALIFIER
  char *name;
#else
  const char *name;
#endif
  int (*callback)(int);
};

#ifdef __GNUC__
struct packed
{
  char c;
  int i;
} __attribute__((packed));

struct packed
{
  char c;
  int i;
} __attribute__((packed));

_Static_assert(sizeof(struct packed) == 5, "packed");
#endif

_Static_assert(
  offsetof(struct iovec, iov_len) == sizeof(void *),
  "layout of struct iovec");
_Static_assert(sizeof(union u) == sizeof(struct iovec), "layout of union u");

int main(void)
{
  struct iovec v = {0, 1};
  union u x = {.v = v};
  struct list l = {&l, 1, "l", 0};
  return (int)x.v.iov_len - l.value;
}
