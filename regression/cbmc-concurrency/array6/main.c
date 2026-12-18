// A thread writes two elements of an array through a pointer to short at
// a constant offset. The left-hand side is a byte extract at a constant
// offset, which updates only the two elements it overlaps; such a write
// need not be atomic, and is not: a racing reader may see one element
// written and the other one not yet.
char a[4];

void worker()
{
  *(short *)&a[0] = 0x0101;
}

int main()
{
__CPROVER_ASYNC_1:
  worker();
  char first = a[0];
  char second = a[1];
  __CPROVER_assert(!(first == 1 && second == 0), "torn write visible");
  return 0;
}
