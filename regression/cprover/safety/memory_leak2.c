void *malloc(__CPROVER_size_t);
void free(void *);
int main()
{
  char *p = malloc(10);
  char *q = malloc(20);
  free(p);
  free(q);
  return 0;
}
