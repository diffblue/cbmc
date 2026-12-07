// --arch avr: 16-bit int and pointers, and a double that is as wide as
// float, but remains a distinct type
int main(void)
{
  __CPROVER_assert(sizeof(int) == 2, "16-bit int");
  __CPROVER_assert(sizeof(long) == 4, "32-bit long");
  __CPROVER_assert(sizeof(void *) == 2, "16-bit pointers");
  __CPROVER_assert(sizeof(double) == 4, "32-bit double");
  __CPROVER_assert((char)-1 < 0, "signed char");
  double d = 0.1;
  float f = 0.1f;
  __CPROVER_assert(d == f, "double has the precision of float");
  __CPROVER_assert(
    _Generic(f + d, double: 1, default: 0), "float + double is a double");
  __CPROVER_assert(_Generic(1.0, double: 1, default: 0), "1.0 is a double");
  unsigned u = 65535u;
  __CPROVER_assert(u + 1 == 0, "unsigned int wraps at 16 bits");
}
