// A sized definition whose size comes only from the initializer refines the
// incomplete type as well; that path must queue the rewrite too.
extern unsigned long nibble[];

unsigned long pick(unsigned long base, unsigned long i)
{
  return base + nibble[i & 3UL];
}

unsigned long nibble[] = {0, 1, 2, 3};

int main(void)
{
  unsigned long base = 1000;
  unsigned long i = 5;
  unsigned long v = pick(base, i);
  __CPROVER_assert(v > 0, "value is positive");
  return 0;
}
