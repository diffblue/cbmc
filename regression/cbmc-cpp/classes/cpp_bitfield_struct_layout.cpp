// N5008 [class.bit]/1 + [basic.align]/1: a class with bit-fields is laid out
// with the bit-fields packed into and padded out to whole allocation units, so
// it has its ABI size and any member read is in bounds.
//
// A struct with only an `unsigned' bit-field has the size of one allocation
// unit (4 bytes), as in C, and reading the bit-field through a reference is
// within the object's bounds for --pointer-check.
struct M
{
  unsigned b : 3;
};
static int read_ref(const M &m)
{
  return m.b;
}
int main()
{
  __CPROVER_assert(sizeof(M) == 4, "bit-field-only struct has its ABI size");
  M m;
  m.b = 5;
  __CPROVER_assert(
    read_ref(m) == 5, "read bit-field through reference (in bounds)");
  return 0;
}
