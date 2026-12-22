// C++98 [cpp.predefined]/1: __cplusplus is 199711L in C++98 and C++03 mode.
// cl has no C++98 mode: without /Zc:__cplusplus, it reports 199711L.

int main()
{
  long value = __cplusplus;
  __CPROVER_assert(value == 199711L, "__cplusplus is 199711L");
  return 0;
}
