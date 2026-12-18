// Linux's vmlinux.h (generated from the kernel's BTF) defines the structure
// that AAPCS64 specifies for va_list itself, with the same tag. With GCC and
// Clang this is a type of its own, distinct from the built-in va_list.
struct __va_list
{
  void *__stack;
  void *__gr_top;
  void *__vr_top;
  int __gr_offs;
  int __vr_offs;
};
typedef struct __va_list va_list;

// The built-in va_list keeps the AAPCS64 layout.
_Static_assert(sizeof(__builtin_va_list) == 32, "va_list size");
_Static_assert(_Alignof(__builtin_va_list) == 8, "va_list alignment");
_Static_assert(
  __builtin_offsetof(__builtin_va_list, __gr_offs) == 24,
  "va_list layout");

int sum(int n, ...)
{
  __builtin_va_list ap;
  __builtin_va_start(ap, n);
  int s = 0;
  for(int i = 0; i < n; ++i)
    s += __builtin_va_arg(ap, int);
  __builtin_va_end(ap);
  return s;
}

int main(void)
{
  va_list k = {0, 0, 0, 1, 2};
  __CPROVER_assert(k.__gr_offs + k.__vr_offs == 3, "struct __va_list");
  __CPROVER_assert(sum(3, 1, 2, 3) == 6, "built-in va_list");
  return 0;
}
