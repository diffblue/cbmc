// va_copy with the va_list types of several targets (selected with --arch and
// --os); on arm64 Linux, va_list is the struct that AAPCS64 specifies
int sum_twice(int n, ...)
{
  __builtin_va_list ap, aq;
  __builtin_va_start(ap, n);
  __builtin_va_copy(aq, ap);
  int s = 0;
  for(int i = 0; i < n; ++i)
    s += __builtin_va_arg(ap, int);
  __builtin_va_end(ap);
  for(int i = 0; i < n; ++i)
    s += __builtin_va_arg(aq, int);
  __builtin_va_end(aq);
  return s;
}

int skip_first(int n, ...)
{
  __builtin_va_list ap, aq;
  __builtin_va_start(ap, n);
  (void)__builtin_va_arg(ap, int);
  // the copy continues where the original is
  __builtin_va_copy(aq, ap);
  int s = __builtin_va_arg(aq, int);
  __builtin_va_end(aq);
  __builtin_va_end(ap);
  return s;
}

int main(void)
{
  __CPROVER_assert(sum_twice(3, 1, 2, 3) == 12, "va_copy at the start");
  __CPROVER_assert(skip_first(2, 10, 20) == 20, "va_copy after va_arg");
  return 0;
}
