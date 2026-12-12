int printf(const char *, ...);
int puts(const char *);
void *malloc(__CPROVER_size_t);
void free(void *);

int main()
{
  char *p = malloc(4);
  if(p == 0)
    return 0;
  p[0] = 'a';
  p[1] = 0;
  printf("%d %s\n", 1, p);                  // fine
  puts(p);                                  // fine
  printf("%5.2f %*d %s\n", 1.0, 3, 4, "x"); // fine
  free(p);
  printf("%s\n", p); // use after free
  return 0;
}
