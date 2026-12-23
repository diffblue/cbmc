int main(void)
{
  __label__ out;
  int x = 0;

  // GCC permits jumping to a label of an enclosing function
  void bail(void)
  {
    goto out;
  }

  bail();
  x = 1;

out:
  return x;
}
