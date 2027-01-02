void *malloc(__CPROVER_size_t);
void free(void *);
_Bool nondet_bool();
char *tracked;
int main()
{
  unsigned len, i;
  __CPROVER_assume(len < 10);
  for(i = 0; i < len; i++)
    ;
  char *p = malloc(i + 1);
  if(nondet_bool())
    tracked = p;
  if(i == 1)
    goto out;
  if(p == tracked)
    tracked = 0;
  free(p);
out:
  __CPROVER_assert(tracked == 0, "property 1"); // fails
  return 0;
}
