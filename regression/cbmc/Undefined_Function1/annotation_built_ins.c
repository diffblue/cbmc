void f(void);

int main()
{
  int x;
  int *p = &x;
  __CPROVER_cover(x > 0);
  __CPROVER_set_must(p, "a");
  __CPROVER_clear_must(p, "a");
  __CPROVER_set_may(p, "a");
  __CPROVER_clear_may(p, "a");
  __CPROVER_cleanup(p, p);
  __CPROVER_allocated_memory(0x1000, sizeof(int));
  __CPROVER_assignable(p, sizeof(int), 0);
  __CPROVER_object_whole(p);
  __CPROVER_object_from(p);
  __CPROVER_object_upto(p, sizeof(int));
  __CPROVER_freeable(p);
  f();
  __CPROVER_assert(x == x, "reached");
  return 0;
}
