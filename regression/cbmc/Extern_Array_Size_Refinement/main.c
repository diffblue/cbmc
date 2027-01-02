// An extern array of unknown size that is indexed before its sized definition
// is typechecked with a size-less type. Once the definition supplies the size,
// the saved references must be rewritten to the concrete array type, or the
// solver sees the same object under two widths and aborts.
extern unsigned long lookup[];

unsigned long lookup_fn(unsigned long base, unsigned long i)
{
  return base + lookup[i & 63UL];
}

unsigned long lookup[64];

int main(void)
{
  unsigned long base = 1000;
  unsigned long i = 5;
  unsigned long v = lookup_fn(base, i);
  __CPROVER_assert(v > 0, "value is positive");
  return 0;
}
