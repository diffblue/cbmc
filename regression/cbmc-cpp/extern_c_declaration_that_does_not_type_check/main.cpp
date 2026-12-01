extern "C"
{
  int f(undeclared_t x);
}

int main()
{
  __CPROVER_assert(false, "must not be reached: the program is ill-formed");
  return 0;
}
