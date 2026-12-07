// --arch cray-t3e: the ILP64 data model of the Cray T3E
int main(void)
{
  __CPROVER_assert(sizeof(short) == 4, "32-bit short");
  __CPROVER_assert(sizeof(int) == 8, "64-bit int");
  __CPROVER_assert(sizeof(long) == 8, "64-bit long");
  __CPROVER_assert(sizeof(void *) == 8, "64-bit pointers");
  int x = 1;
  __CPROVER_assert(*(char *)&x == 0, "big-endian");
  unsigned u = 0xffffffffu;
  __CPROVER_assert(u + 1 != 0, "int has more than 32 bits");
#ifndef _CRAYT3E
  __CPROVER_assert(0, "_CRAYT3E is defined");
#endif
}
