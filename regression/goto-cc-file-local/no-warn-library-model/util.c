// A file-local strlen, without including <string.h> (C11 7.1.3 permits this).
// It is mangled to __CPROVER_file_local_util_c_strlen.
typedef __typeof__(sizeof(int)) size_t;
static size_t strlen(const char *s)
{
  size_t n = 0;
  while(s[n] != 0)
    ++n;
  return n;
}
size_t util_length(const char *s)
{
  return strlen(s);
}
