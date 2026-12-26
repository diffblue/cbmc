int main(int argc, char **argv)
{
  int n = argc;
  // The array size depends on an object declared in the initializer, so it is
  // only known after the initializer has been evaluated.
  __auto_type p = ({
    int m = n + 1;
    (int(*)[m])0;
  });
  return p == 0;
}
