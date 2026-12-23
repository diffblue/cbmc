// Both translation units define a static function `f` containing a nested
// function `h` that uses a variable of `f`. Nested functions have no linkage,
// so linking must keep both, together with their static chains.
static int f(void)
{
  int v = 1;

  int h(void)
  {
    return v;
  }

  int (*p)(void) = h;
  return h() + p();
}

int fa(void)
{
  return f();
}

int fb(void);

int main(void)
{
  __CPROVER_assert(fa() == 2, "nested function in file_local.c");
  __CPROVER_assert(fb() == 4, "nested function in file_local_other.c");
  return 0;
}
