int main()
{
  const char *input;
  __CPROVER_assume(__CPROVER_is_cstring(input));
  __CPROVER_size_t i = 0;
  while(input[i] != 'x') // may run past the terminator
    ++i;
  return 0;
}
