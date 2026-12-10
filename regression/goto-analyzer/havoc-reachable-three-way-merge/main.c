int g;
int h;
int *p;

static void clobber(void)
{
#ifdef __GNUC__
  asm volatile("cli" ::: "memory");
#else
  __asm { cli }
#endif
}

static void write_through_pointer(void)
{
  *p = 3;
}

static void set_h(void)
{
  h = 2;
}

int main()
{
  g = 1;
  clobber();
  __CPROVER_assert(g == 1, "known at the entry of the callee"); // may change

  g = 2;
  clobber();
  __CPROVER_assert(g == 2, "unknown at the entry of the callee"); // may change

  int local = 3;
  int *alias = &local;
  clobber();
  __CPROVER_assert(local == 3, "address-taken local"); // may change

  g = 4;
  write_through_pointer();
  __CPROVER_assert(g == 4, "written through a pointer"); // may change

  g = 5;
  set_h();
  __CPROVER_assert(g == 5, "not changed by the callee"); // unchanged
  __CPROVER_assert(h == 2, "assigned by the callee");    // unchanged
  return 0;
}
