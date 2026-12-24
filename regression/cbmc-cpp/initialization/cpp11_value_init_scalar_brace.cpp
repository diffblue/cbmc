// Per [expr.type.conv]/1.4 and [dcl.init.list]/3.11:
// A functional-style cast with a braced-init-list of the form T{} (no
// elements) performs value-initialization.  For scalar types the
// result is zero.

int get_int()
{
  return int{};
}

double get_double()
{
  return double{};
}

int main()
{
  __CPROVER_assert(get_int() == 0, "int{} value-initializes to 0");
  __CPROVER_assert(get_double() == 0.0, "double{} value-initializes to 0.0");
  return 0;
}
