int main(int argc, char **argv)
{
  int n = argc + 1;
  int a[n];
  a[0] = 1;

  // the type of a depends on n of the activation of main
  int get(void)
  {
    return a[0];
  }

  return get();
}
