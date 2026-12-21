// The C translation unit of the test, which links it with the C++ unit
int cpp_shift(int x);
int c_shift(int x)
{
  return x << 31;
}
int call_cpp_shift(void)
{
  return cpp_shift(1);
}
