extern "C" __SIZE_TYPE__ strlen(const char *);

// strlen is not constexpr, and clang++ does not evaluate it in constant
// expressions (__builtin_strlen is constexpr)
static_assert(__builtin_strlen("abc") == 3, "built-in");
static_assert(strlen("abc") == 3, "static assertion");

int main()
{
  return 0;
}
