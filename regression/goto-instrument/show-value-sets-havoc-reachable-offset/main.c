int a[2];
int *pa = a;
int x;
int *px = &x;

int main()
{
#ifdef __GNUC__
  asm volatile("unmodeled_instruction" ::: "memory");
#else
  __asm { unmodeled_instruction }
#endif
  int *r = pa;
  return 0;
}
