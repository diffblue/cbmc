void *malloc(__CPROVER_size_t);
void free(void *);
int main()
{
  char data[10];
  data[9] = 0;

  // a loop with a branch, before the first allocation
  for(char *r = data; *r; ++r)
    if(*r == '\n')
      *r = ' ';
  char *p = malloc(1);
  free(p);
  return 0;
}
