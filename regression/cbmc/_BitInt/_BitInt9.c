// GCC and Clang support _BitInt and the wb suffix in all C modes
_BitInt(33) x = 5wb;
unsigned _BitInt(7) y = 3uwb;

int main(void)
{
  __CPROVER_assert(x + y == 8, "sum");
  __CPROVER_assert(sizeof(1wb) == 1 && sizeof(0x80wb) == 2, "constants");
  __CPROVER_assert(sizeof(256uwb) == 2 && sizeof(0uwb) == 1, "unsigned");
  return 0;
}
