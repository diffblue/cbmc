int main(int argc, char *argv[])
{
  if(argc > 1)
    __CPROVER_assert(argv[1] != 0, "argv[1] non-null");
  return 0;
}
