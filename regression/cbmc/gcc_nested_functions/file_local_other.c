// See file_local.c.
static int f(void)
{
  int v = 2;

  int h(void)
  {
    return v;
  }

  int (*p)(void) = h;
  return h() + p();
}

int fb(void)
{
  return f();
}
