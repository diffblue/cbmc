// See file_local.c.
static int f(void)
{
  int h(void)
  {
    return 2;
  }

  return h();
}

int fb(void)
{
  return f();
}
