// Folding would drop the read of the volatile object v in the left operand of
// the comma operator; GCC rejects this assertion as not constant, too.
volatile int v;
_Static_assert(__builtin_strlen((v, "abc")) == 3, "");

int main()
{
  return 0;
}
