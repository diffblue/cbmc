// --arch msp430 and --arch msp430x: 16-bit int; 16-bit pointers in the
// small memory model, 32-bit in the large data model
int main(void)
{
  __CPROVER_assert(sizeof(int) == 2, "16-bit int");
  __CPROVER_assert(sizeof(long) == 4, "32-bit long");
  __CPROVER_assert(sizeof(double) == 8, "64-bit double");
  __CPROVER_assert((char)-1 > 0, "unsigned char, as in GCC and the EABI");
#ifdef __MSP430X_LARGE__
  __CPROVER_assert(sizeof(void *) == 4, "pointers stored in 32 bits");
#else
  __CPROVER_assert(sizeof(void *) == 2, "16-bit pointers");
#endif
}
