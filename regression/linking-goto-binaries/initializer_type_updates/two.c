int g(int x)
{
  return 2 * x;
}

// k is defined with a prototype in three.c
int k();
int (*kp)() = k;

int k_value(void)
{
  return kp(1);
}
