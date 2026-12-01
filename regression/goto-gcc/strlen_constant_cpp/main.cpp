extern "C" __SIZE_TYPE__ strlen(const char *);

// g++ evaluates the built-in strlen of a string literal at compile time, also
// where C++ requires a constant expression
static_assert(strlen("abc") == 3, "static assertion");

enum
{
  N = strlen("abcd")
};

int main()
{
  return N == 4 ? 0 : 1;
}
