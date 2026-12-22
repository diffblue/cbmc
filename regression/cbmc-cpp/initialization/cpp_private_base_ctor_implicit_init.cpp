// A derived class's constructor must be able to access the base-class
// constructor that initializes the base subobject ([class.base.init],
// [class.access.base]).  Here the base's default constructor is private
// and the derived constructor initializes the base implicitly (no
// mem-initializer names it); access control applies to that implicit
// initialization too, so the program is ill-formed.

struct base
{
private:
  base()
  {
  }
};

struct derived : base
{
  derived()
  {
  }
};

int main()
{
  derived d;
  return 0;
}
