struct rec
{
  unsigned k;
  long v[3];
  int last;
};
union wrap
{
  struct rec r;
  unsigned first;
};
static union wrap w;

static void set(struct rec *p)
{
  for(unsigned i = 0; i < 3; ++i)
    p->v[i] = 10 + i;
  p->last = 4;
}

int main(void)
{
  set(&w.r);
  __CPROVER_assert(
    w.r.v[0] == 10 && w.r.v[1] == 11 && w.r.v[2] == 12,
    "elements written in the loop");
  __CPROVER_assert(w.r.last == 4, "member written after the loop");

  for(unsigned i = 0; i < 3; ++i)
    w.r.v[i] = 20;
  w.r.k = 9;
  __CPROVER_assert(w.r.v[2] == 20, "element written in a loop in main");
  __CPROVER_assert(w.first == 9, "overlapping member");

  __CPROVER_assert(w.r.v[0] == 10, "WRONG (must FAIL)");
  return 0;
}
