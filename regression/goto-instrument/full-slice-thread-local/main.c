__CPROVER_thread_local int thread_local_global = 5;
int global = 5;

void check(void)
{
  __CPROVER_assert(thread_local_global == 5, "thread-local global");
  __CPROVER_assert(global == 5, "global");
}

int main(void)
{
  check();
  return 0;
}
