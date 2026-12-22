// preprocessed input, as preprocessing for --winx64 fails on non-x86 hosts
struct S
{
  int a;
  int b;
};

unsigned short cw = 0x1234;

int main(void)
{
  // the operand of fnstcw is a variable whose name is unique
  unsigned short own;
  __asm { fnstcw own }
  __CPROVER_assert((own >> 10 & 3) == 0, "unique name"); // holds

  // the operand of fnstcw names the global cw, but there is also a local cw,
  // which is not in scope here
  {
    unsigned short cw = 0;
    (void)cw;
  }
  __asm { fnstcw cw }
  __CPROVER_assert(cw == 0x1234, "global cw unchanged"); // fails

  // a member access names the variable that contains the member
  struct S s = {0, 0};
  __asm { mov s.a, 1 }
  __CPROVER_assert(s.a == 0, "member written"); // fails

  return 0;
}
