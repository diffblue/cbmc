#include <stdlib.h>

int nondet_int(void);
void use(int);

// Array elements are read in every kind of instruction, not only on the
// right-hand side of an assignment.
int array_element_reads(void)
{
  int v[8];
  v[0] = 0;
  use(v[0]);
  use(v[3]);
  int i = nondet_int() & 7;
  use(v[i]);
  if(v[2])
    return 1;
  return v[4];
}

// Reads that ?:, && and || evaluate only where the value is initialized.
void guarded_reads(void)
{
  int x;
  int set = 0;
  if(nondet_int())
  {
    x = 1;
    set = 1;
    use(0); // not a branch that --paths if-converts
  }
  use(set ? x : 0);
  use(set && x);
  use(!set || x);
  use(set ? 0 : x);
}

// The target of a pointer to fresh heap memory is read in a call.
void heap_read_in_call(void)
{
  int *p = malloc(sizeof(int));
  if(p)
    use(*p);
}

// A write with a non-constant index initializes the elements of v only, not
// those of vec, whose name extends v's.
int write_with_symbolic_index(void)
{
  int v[8];
  int vec[8];
  int i = nondet_int() & 7;
  v[i] = 1;
  int r = vec[0];
  return r;
}

// A branch that only assigns, which --paths if-converts into
// x = c ? 1 : x and set = c ? 1 : set.
void if_converted_branch(void)
{
  int x;
  int set = 0;
  if(nondet_int())
  {
    x = 1;
    set = 1;
  }
  use(set ? x : 0);
  use(set ? 0 : x);
}

int main(void)
{
  return 0;
}
