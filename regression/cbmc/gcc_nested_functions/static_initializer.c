int main(void)
{
  int h(void)
  {
    return 1;
  }

  // GCC rejects this: the address of a nested function is not a constant
  static int (*p)(void) = h;

  return p();
}
