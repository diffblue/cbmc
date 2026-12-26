// the C translation unit of cpp_unit.cpp
int cpp_shift(int x);
int c_shift(int x)
{
  return x << 31;
}
int call_cpp_shift(void)
{
  return cpp_shift(1);
}
