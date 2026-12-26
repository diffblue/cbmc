int nondet_int(void);
void use(int);

int main()
{
  // read only where it is initialized
  int guarded;
  int *p = &guarded;
  int set = 0;
  if(nondet_int())
  {
    *p = 1;
    set = 1;
  }
  use(set ? guarded : 0);
  use(set && guarded);

  // read on the path that jumps over the write
  int skipped;
  int *q = &skipped;
  int c = nondet_int();
  if(c)
    *q = 1;
  use(skipped);

  // read in a condition and in the return value
  int in_condition;
  int *r = &in_condition;
  if(in_condition)
    return 1;

  int returned;
  int *t = &returned;
  return returned;
}
