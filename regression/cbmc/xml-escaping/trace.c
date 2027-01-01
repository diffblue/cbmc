#include <stdio.h>

// The assembler names of g and f, which CBMC uses as their identifiers,
// contain a control character and a byte that is not well-formed UTF-8.
int g __asm__("g\001h\377");
void f(void) __asm__("f\001g\377");

void f(void)
{
  g = 1;
}

int main(void)
{
  int x;
  __CPROVER_input("in\001put", x);
  printf("x\001y\033[0m\n");
  printf("\377a\303(\357\277\276caf\303\251|\n");
  f();
  __CPROVER_assert(x == 0, "fails\001here");
  return 0;
}
