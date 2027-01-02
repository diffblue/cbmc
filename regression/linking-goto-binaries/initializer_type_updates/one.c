int f(void)
{
  return 1;
}

// g is defined with a prototype in two.c
int g();
int (*gp)() = g;

int g_value(void)
{
  return gp(1);
}
