// An explicit call of the replaceable allocation function ::operator new[].
int main()
{
  int *q = static_cast<int *>(::operator new[](2 * sizeof(int)));
  q[0] = 1;
  q[1] = 2;
  __CPROVER_assert(q[0] + q[1] == 3, "explicit operator new[] call");
  ::operator delete[](q);
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
