int a[2];
int *pa = a;
int x;
int *px = &x;

int main()
{
#ifdef __GNUC__
  asm volatile("cli" ::: "memory");
#else
  __asm { cli }
#endif
  int *r = pa;
  return 0;
}
