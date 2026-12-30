struct A
{
  A() : value(1)
  {
  }
  int value;
};

struct B
{
  A a;
  int n;
};

A global_a;

int main()
{
  B b1, b2;
  b1.n = 2;
  b2 = b1;
  __CPROVER_assert(b2.n == 2 && global_a.value == 1, "copied");
  return 0;
}
