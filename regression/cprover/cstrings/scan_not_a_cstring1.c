int main()
{
  char buffer[16]; // no terminator
  __CPROVER_size_t i = 0;
  while(buffer[i] != 0)
    ++i;
  return 0;
}
