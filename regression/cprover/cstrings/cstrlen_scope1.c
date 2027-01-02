__CPROVER_size_t my_strlen(const char *s)
{
  return __CPROVER_cstrlen(s);
}

int main()
{
  const char *data;
  __CPROVER_assume(__CPROVER_is_cstring(data));
  char dst[16];

  // the call enters and exits the scope of the parameter
  if(my_strlen(data) < sizeof(dst))
  {
    __CPROVER_assert(
      __CPROVER_w_ok(dst, __CPROVER_cstrlen(data) + 1), "property 1"); // passes
  }

  return 0;
}
