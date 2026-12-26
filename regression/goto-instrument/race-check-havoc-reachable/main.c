int g;

static void thread(void)
{
#ifdef __GNUC__
  asm volatile("cli" ::: "memory");
#else
  __asm { cli }
#endif
}

int main()
{
__CPROVER_ASYNC_1:
  thread();
  g = 1;
  return 0;
}
