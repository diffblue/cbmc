// the immediate forms of the barrier options
int main(void)
{
  asm volatile("dmb #9"); // ishld
  asm volatile("dmb #10"); // ishst
  asm volatile("dsb #15"); // sy
  asm volatile("isb #15"); // sy
  asm volatile("dmb #0x0"); // reserved
  return 0;
}
