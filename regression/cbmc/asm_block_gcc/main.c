int main(void)
{
  // an Intel-syntax block (gcc and clang -fasm-blocks, MSVC) names the
  // variables it accesses
  int x = 0;
  __asm { mov x, 1 }
  __CPROVER_assert(x == 0, "x unchanged"); // fails

  int y = 0;
#ifdef __GNUC__
  __asm__ { mov y, 1 }
#else
  y = 1;
#endif
  __CPROVER_assert(y == 0, "y unchanged"); // fails

  int z = 0;
  __asm { mov eax, 1 }
  __CPROVER_assert(z == 0, "z unchanged"); // holds

  return 0;
}
