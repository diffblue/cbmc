// A pointer stored in an object that unmodeled inline assembly may change
// has more candidate values (here: 70 objects of type int, and its own
// previous value) than symbolic execution restricts pointers to. It must
// then be assigned an arbitrary value, not one of the first candidates only.

int g00;
int g01;
int g02;
int g03;
int g04;
int g05;
int g06;
int g07;
int g08;
int g09;
int g10;
int g11;
int g12;
int g13;
int g14;
int g15;
int g16;
int g17;
int g18;
int g19;
int g20;
int g21;
int g22;
int g23;
int g24;
int g25;
int g26;
int g27;
int g28;
int g29;
int g30;
int g31;
int g32;
int g33;
int g34;
int g35;
int g36;
int g37;
int g38;
int g39;
int g40;
int g41;
int g42;
int g43;
int g44;
int g45;
int g46;
int g47;
int g48;
int g49;
int g50;
int g51;
int g52;
int g53;
int g54;
int g55;
int g56;
int g57;
int g58;
int g59;
int g60;
int g61;
int g62;
int g63;
int g64;
int g65;
int g66;
int g67;
int g68;
int g69;
int *p = &g00;

// a pointer with few candidates remains restricted to them
struct S
{
  int x;
} s1, s2;
struct S *sp = &s1;

int main(void)
{
  asm volatile("cli" ::: "memory");
  __CPROVER_assert(p != &g69, "many candidates");
  __CPROVER_assert(p == &g00, "previous value");
  __CPROVER_assert(sp == &s1 || sp == &s2 || sp == 0, "few candidates");
  // the assembly may have stored &g69 in p, although no pointer pointed to
  // g69 before
  g69 = 0;
  *p = 1;
  __CPROVER_assert(g69 == 0, "write through the pointer");
  return 0;
}
