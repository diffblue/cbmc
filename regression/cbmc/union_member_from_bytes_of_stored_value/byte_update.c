union pointers
{
  void *object;
  struct
  {
    void *ptr;
    long adj;
  } member_pointer;
};

union storage
{
  union pointers unused;
  char pod[sizeof(union pointers)];
};

struct function
{
  union storage functor;
  int (*invoker)(const union storage *, int);
};

struct bound
{
  int (*f)(int, int);
  int k;
};

int add(int a, int b)
{
  return a + b;
}

int sub(int a, int b)
{
  return a - b;
}

struct bound bound_add = {add, 10};

void **access(union storage *d)
{
  return (void **)(void *)d->pod;
}

int invoke(const union storage *d, int a)
{
  const struct bound *p = (const struct bound *)d->unused.object;
  return p->f(a, p->k);
}

void init(struct function *fn)
{
  fn->functor = (union storage){.unused = {.member_pointer = {0, 0}}};
  // stores a pointer of another type than any member into the first bytes
  *(struct bound **)access(&fn->functor) = &bound_add;
  fn->invoker = invoke;
}

int main()
{
  int (*volatile keep)(int, int) = sub;
  struct function fn;
  init(&fn);
  __CPROVER_assert(fn.invoker(&fn.functor, 4) == 14, "stored pointer");
  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
