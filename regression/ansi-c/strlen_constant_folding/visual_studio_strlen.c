__CPROVER_size_t strlen(const char *);

// cl (19.14 to 19.51) does not evaluate strlen at compile time, in C or C++
// ("error C2057: expected constant expression")
enum
{
  N = strlen("abc")
};

int main(void)
{
  return N;
}
