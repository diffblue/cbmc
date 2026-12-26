int main()
{
  const char *input;
  __CPROVER_assume(__CPROVER_is_cstring(input));
  char data[16];

  // input was valid before data entered scope, and thus cannot point to data
  data[0] = input[0];
  data[1] = 0;
  __CPROVER_assert(input[0] == data[0], "property 1");
  __CPROVER_assert(__CPROVER_is_cstring(data), "property 2");
  return 0;
}
