int f(void)
{
  static int a = 1;
  // a is not const-qualified
  static int b = a;
  return b;
}

int main(void)
{
  return f();
}
