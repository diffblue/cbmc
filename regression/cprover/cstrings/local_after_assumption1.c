int main()
{
  const char *input;
  __CPROVER_assume(__CPROVER_is_cstring(input));
  char data[16];
  __CPROVER_size_t i = 0;

  // the loop stops at the terminator of input, which is within its object
  for(; input[i] != 0 && i < sizeof(data) - 1; ++i)
    data[i] = input[i];

  data[i] = 0;
  __CPROVER_assert(__CPROVER_is_cstring(data), "property 1"); // passes
  return 0;
}
