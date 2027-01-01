int main(int argc, char **argv)
{
  __CPROVER_assert(argc >= 0, "property 1"); // passes
  return 0;
}
