// Both translation units define a static function `f` containing a nested
// function `h`. Nested functions have no linkage, so linking must keep both.
static int f(void)
{
  int h(void)
  {
    return 1;
  }

  return h();
}

int fa(void)
{
  return f();
}

int fb(void);

int main(void)
{
  __CPROVER_assert(fa() == 1, "nested function in file_local.c");
  __CPROVER_assert(fb() == 2, "nested function in file_local_other.c");
  return 0;
}
