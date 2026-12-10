int flag;

void isr(void)
{
#ifdef __GNUC__
  asm volatile("unmodeled_instruction" ::: "memory");
#else
  __asm { unmodeled_instruction }
#endif
}

int main()
{
  flag = 0;
  int v = flag;
  __CPROVER_assert(v == 0, "the handler may run before the read");
  return 0;
}
