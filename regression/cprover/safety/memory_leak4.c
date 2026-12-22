void *malloc(__CPROVER_size_t);
void free(void *);

int main()
{
  // a loop before the allocation
  unsigned len, i;
  __CPROVER_assume(len < 10);
  for(i = 0; i < len; i++)
    ;

  char *p = malloc(i + 1);

  // leaks on the early return
  if(i == 1)
    return 0;

  free(p);
  return 0;
}
