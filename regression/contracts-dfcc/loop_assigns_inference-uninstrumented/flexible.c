#include <stdlib.h>

// Structs whose last member is an array that the objects may extend beyond:
// a flexible array member, a zero-length array, and an array of one element.
struct F
{
  int n;
  char data[];
};

struct Z
{
  int n;
  char data[0];
};

struct H
{
  int n;
  char data[1];
};

// Functions that DFCC does not instrument (through their `nondet` prefix) and
// write an element of that member.
void nondet_fill_f(struct F *p, int i)
{
  p->data[i] = 5;
}

void nondet_fill_z(struct Z *p, int i)
{
  p->data[i] = 5;
}

void nondet_fill_h(struct H *p, int i)
{
  p->data[i] = 5;
}

void loop(struct F *f, struct Z *z, struct H *h)
{
  // The writes happen in a later iteration than the first, so that the
  // assertions after the loop only fail if the loop havocs their targets.
  for(int i = 0; i < 10; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 10)
    // clang-format on
    {
      if(i == 5)
      {
        nondet_fill_f(f, 1);
        nondet_fill_z(z, 1);
        nondet_fill_h(h, 2);
      }
    }
}

int main()
{
  struct F *f = malloc(sizeof(struct F) + 4);
  struct Z *z = malloc(sizeof(struct Z) + 4);
  struct H *h = malloc(sizeof(struct H) + 4);
  __CPROVER_assume(f && z && h);
  f->data[1] = 0;
  z->data[1] = 0;
  h->data[2] = 0;
  loop(f, z, h);
  __CPROVER_assert(f->data[1] == 0, "f->data[1] written");
  __CPROVER_assert(z->data[1] == 0, "z->data[1] written");
  __CPROVER_assert(h->data[2] == 0, "h->data[2] written");
  return 0;
}
