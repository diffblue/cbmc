typedef __CPROVER_fixedbv[8][4] element;

int main()
{
  unsigned n;
  __CPROVER_assume(n >= 8 && n < 100);
  // variable-length arrays keep symex from simplifying the byte extract away
  element b[n];
  long q[n];
  q[0] = *(long *)b;
  __CPROVER_assert(q[0] == *(long *)b, "same");
}
