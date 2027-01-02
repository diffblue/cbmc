int main(int argc, char **argv)
{
  (void)argv;
  if(argc > 1)
    goto l;
  argc = 2;
l:
  int x = argc;
  return x;
}
