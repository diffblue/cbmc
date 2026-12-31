#define N 256

struct s
{
  int a;
  int b;
};

struct s *objects[N];

int main()
{
  for(int i = 0; i < N; i++)
    objects[i] = __CPROVER_allocate(sizeof(struct s), 1);

  unsigned k;
  __CPROVER_assume(k < N);
  struct s *p = objects[k];

  // Each write is a case split over the N objects p may point to, and the
  // guard of each case compares p with the addresses of the objects before.
  p->a = 1;
  p->a = 2;

  __CPROVER_assert(p->a == 2, "the last write through p");
  __CPROVER_assert(p->a == 1, "an older value");
  __CPROVER_assert(objects[0]->b == 0, "a field no write touches");
  return 0;
}
