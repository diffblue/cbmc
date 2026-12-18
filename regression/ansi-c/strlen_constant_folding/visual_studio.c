// cl (19.14 to 19.51) does not evaluate __builtin_strlen at compile time in C
// ("error C2057: expected constant expression"), unlike GCC and Clang
enum
{
  N = __builtin_strlen("abc")
};

int main(void)
{
  return N;
}
