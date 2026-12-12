void *malloc(__CPROVER_size_t);
void free(void *);
void *memset(void *, int, __CPROVER_size_t);

int main()
{
  char *p = malloc(10);
  memset(p, 0, 11); // bounds
  free(p);
  memset(p, 0, 10); // lifetime
  memset(0, 0, 10); // null
  return 0;
}
