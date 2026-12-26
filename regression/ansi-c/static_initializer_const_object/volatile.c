int f(void)
{
  static const volatile int a = 1;
  // reading a volatile object is not a constant expression
  static int b = a;
  return b;
}

int main(void)
{
  return f();
}
