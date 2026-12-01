int flag;

void isr(void)
{
#ifdef __GNUC__
  asm volatile("cli" ::: "memory");
#else
  __asm { cli }
#endif
}

int main()
{
  flag = 0;
  int v = flag;
  __CPROVER_assert(v == 0, "the handler may run before the read");
  return 0;
}
