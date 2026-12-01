int main(void)
{
  // an empty template with an output tied to an input, as in the Linux
  // kernel's RELOC_HIDE and OPTIMIZER_HIDE_VAR: the output receives the value
  // of the input
  int x = 0, y = 5;
  asm("" : "=r"(x) : "0"(y));
  __CPROVER_assert(x == 5, "tied output");

  // the same, with a symbolic name
  int a = 0, b = 6;
  asm("" : [out] "=r"(a) : "[out]"(b));
  __CPROVER_assert(a == 6, "tied named output");

  // an output that is not tied to an input receives the contents of a
  // register that CBMC does not know
  int z = 0, w = 7;
  asm volatile("nop" : "=a"(z) : "a"(w));
  __CPROVER_assert(z == 0, "untied output"); // fails

  // an in-out operand keeps its value
  int c = 8;
  asm("" : "+r"(c));
  __CPROVER_assert(c == 8, "in-out operand");

  // all inputs are read before any output is written
  int p = 1, q = 2;
  asm("" : "=r"(p), "=r"(q) : "0"(q), "1"(p));
  __CPROVER_assert(p == 2 && q == 1, "swapped");

  // the addresses of the outputs are those before the statement
  int idx = 0, arr[2] = {0, 0};
  asm("" : "=r"(idx), "=r"(arr[idx]) : "0"(1), "1"(9));
  __CPROVER_assert(idx == 1 && arr[0] == 9 && arr[1] == 0, "addresses");

  // the upper bits of a wider output are not known
  long long wide = 0;
  int narrow = 3;
  asm("" : "=r"(wide) : "0"(narrow));
  __CPROVER_assert(wide == 3, "wider output"); // fails

  // an output that a modeled instruction writes is not changed otherwise
  unsigned short cw;
  asm volatile("fnstcw %0" : "=m"(cw));
  __CPROVER_assert((cw >> 10 & 3) == 0, "written by fnstcw");

  return 0;
}
