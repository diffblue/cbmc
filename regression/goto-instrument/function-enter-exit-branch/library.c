// malloc and free have no body in the goto binary that goto-instrument reads:
// cbmc adds the C library models later, unless goto-instrument --add-library
// adds them first.
void *malloc(__CPROVER_size_t);
void free(void *);

int n;

void h(const char *s)
{
  (void)s;
  ++n;
}

int main(void)
{
  int *p = malloc(sizeof(int));
  __CPROVER_assert(n == 1, "malloc is not entered");
  if(p)
    *p = 1;
  free(p);
  return 0;
}
