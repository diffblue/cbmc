void *malloc(__CPROVER_size_t);
void free(void *);

int main()
{
  int condition;
  char *p = malloc(10);

  if(condition)
    free(p);

  // leaks when the condition does not hold
  return 0;
}
