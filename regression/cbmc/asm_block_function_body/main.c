#ifdef __GNUC__
// an asm block as a function body, as with Apple gcc -fasm-blocks: like an
// MSVC block, it uses Intel syntax and names the parameters
// clang-format off
void asm test(int *p)
{
  mov eax, p
  mov dword ptr [eax], 1
}
// clang-format on
#endif

int main()
{
  int x = 0;
#ifdef __GNUC__
  test(&x);
#else
  x = 1;
#endif
  __CPROVER_assert(x == 0, "x unchanged"); // fails
  return 0;
}
