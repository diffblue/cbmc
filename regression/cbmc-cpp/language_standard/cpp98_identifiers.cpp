// The keywords that C++11 and C23 introduced are ordinary identifiers in
// C++98.  (static_assert is not among them: cbmc's Visual Studio mode, like
// Visual Studio, recognises it in all modes.)
int main()
{
  int nullptr = 1;
  int constexpr = 2;
  int alignas = 3;
  int alignof = 4;
  int thread_local = 5;
  __CPROVER_assert(
    nullptr + constexpr + alignas + alignof + thread_local == 15,
    "C++11 keywords are identifiers");
  return 0;
}
