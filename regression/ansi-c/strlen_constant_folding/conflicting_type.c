// With another return type than size_t, strlen is not the built-in function
// (GCC warns about conflicting types for the built-in function).
unsigned strlen(const char *);

_Static_assert(strlen("abc") == 3, "static assertion");

int main(void)
{
  return 0;
}
