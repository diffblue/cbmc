void *malloc(__CPROVER_size_t);
void free(void *);

int main()
{
  unsigned n;
  char *p = malloc(n);

  // the first object is lost
  p = malloc(n + 1);

  free(p);
  return 0;
}
