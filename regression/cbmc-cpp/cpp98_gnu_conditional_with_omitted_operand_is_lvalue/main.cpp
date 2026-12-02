// GNU `x ?: y' with lvalue operands of the same type is an lvalue in C++.
int main()
{
  int a = 0, b = 0;
  (a ?: b) = 3;
  __CPROVER_assert(a == 0 && b == 3, "assignment to (a ?: b)");
  int &r = a ?: b;
  r = 4;
  __CPROVER_assert(b == 4, "int &r = a ?: b");
  a = 1;
  (a ?: b) = 5;
  __CPROVER_assert(a == 5 && b == 4, "x chosen as lvalue");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
