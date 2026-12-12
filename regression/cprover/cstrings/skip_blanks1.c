const char *skip_blanks(const char *s)
{
  while(*s == ' ')
    s++;
  return s;
}

int main()
{
  const char *input;
  __CPROVER_assume(__CPROVER_is_cstring(input));
  const char *rest = skip_blanks(input);
  __CPROVER_assert(__CPROVER_is_cstring(rest), "property 1"); // passes
  return 0;
}
