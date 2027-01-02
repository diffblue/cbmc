void *malloc(__CPROVER_size_t);
int main()
{
  char *dst = malloc(16);
  __CPROVER_bool b;
  b = 1; // a Boolean variable enters its scope after the allocation
  if(dst == 0)
    return 0;
  __CPROVER_assert(__CPROVER_w_ok(dst, 1), "w_ok");
  return 0;
}
