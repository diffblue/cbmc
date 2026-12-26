int calls;
int buf[4];

int next_int(void)
{
  return calls++;
}

int *next_pointer(void)
{
  return buf + calls++;
}

int main()
{
  // Integer expressions whose value simplifies to 0 but which have side
  // effects, converted to a pointer without a cast (accepted by cbmc, while
  // GCC 14 and later reject them by default, -Wint-conversion).
  // The two calls return different values, so neither difference is 0.
  void *r1 = next_int() - next_int();
  __CPROVER_assert(calls == 2, "both calls are evaluated");
  __CPROVER_assert(r1 != 0, "the result is not a null pointer");

  void *r2 = next_pointer() - next_pointer();
  __CPROVER_assert(calls == 4, "both pointer calls are evaluated");
  __CPROVER_assert(r2 != 0, "the pointer result is not a null pointer");

  int x = 1;
  int *r3 = (x = 0);
  __CPROVER_assert(x == 0, "the assignment is evaluated");
  __CPROVER_assert(r3 == 0, "the assignment's result is a null pointer");
  return 0;
}
