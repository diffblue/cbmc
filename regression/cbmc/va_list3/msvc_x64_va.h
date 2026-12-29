// The <stdarg.h> macros of Visual Studio for x64 (vadefs.h, the _M_X64
// case), with __int64 written as long long.  Each variadic argument takes
// 8 bytes of the argument area.  An argument of 1, 2, 4 or 8 bytes is passed
// by value in these 8 bytes; any other argument is passed by reference: the
// 8 bytes hold its address, and va_arg reads the argument through it.
typedef char *va_list;
void __va_start(va_list *, ...);
#define va_start(ap, x) ((void)(__va_start(&(ap), (x))))
#define va_arg(ap, t)                                                          \
  ((sizeof(t) > sizeof(long long) || (sizeof(t) & (sizeof(t) - 1)) != 0)       \
     ? **(t **)(((ap) += sizeof(long long)) - sizeof(long long))               \
     : *(t *)(((ap) += sizeof(long long)) - sizeof(long long)))
#define va_end(ap) ((void)((ap) = (va_list)0))
