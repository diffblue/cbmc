int main()
{
  __asm__ volatile("lfence");
  return 0;
}
