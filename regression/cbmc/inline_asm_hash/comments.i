int main(void)
{
  asm volatile("mfence # x86 comment");
  asm volatile("sync # Power comment");
  return 0;
}
