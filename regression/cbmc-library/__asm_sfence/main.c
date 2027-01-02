int main()
{
  __asm__ volatile("sfence");
  return 0;
}
