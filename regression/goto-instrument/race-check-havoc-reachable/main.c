int g;

static void thread(void)
{
#ifdef __GNUC__
  asm volatile("unmodeled_instruction" ::: "memory");
#else
  __asm { unmodeled_instruction }
#endif
}

int main()
{
__CPROVER_ASYNC_1:
  thread();
  g = 1;
  return 0;
}
