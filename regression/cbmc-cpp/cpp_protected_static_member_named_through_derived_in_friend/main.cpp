// as CBMC's own restrict_function_pointers unit test: a friend of a class
// derived from function_pointer_restrictionst calls its protected static
// member functions through the derived class
struct base
{
protected:
  static int parse(int x)
  {
    return x + 1;
  }
  int member = 4;
};

class derived : public base
{
  friend int test();
};

int test()
{
  derived d;
  return derived::parse(2) + d.member;
}

int main()
{
  __CPROVER_assert(test() == 7, "friend of the derived class");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
