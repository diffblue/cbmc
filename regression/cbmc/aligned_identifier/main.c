#include <assert.h>
#include <stddef.h>

// The Linux kernel (drivers/firmware/qcom/qcom_qseecom_uefisecapp.c) names a
// local variable __aligned; its __aligned(x) is a function-like macro, which
// does not expand the bare identifier.
size_t align_up(size_t len, size_t align)
{
  size_t __aligned;
  __aligned = (len + align - 1) & ~(align - 1);
  return __aligned;
}

int __aligned__ = 3;

struct s
{
  int __aligned;
  char c __attribute__((__aligned__(8)));
};

int main(void)
{
  struct s x = {.__aligned = 1, .c = 2};
  assert(align_up(5, 4) == 8);
  assert(__aligned__ == 3);
  assert(x.__aligned == 1);
  assert(__builtin_offsetof(struct s, c) == 8);
  return 0;
}
