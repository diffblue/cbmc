void *malloc(__CPROVER_size_t);
void free(void *);
int main()
{
  char *p = malloc(10);
  char *q = 0;
  char a[4];
  char c = p[10]; // bounds
  free(p);
  c = p[0]; // lifetime
  c = *q;   // null
  a[1] = 0; // fine
  return 0;
}
