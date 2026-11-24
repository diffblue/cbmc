// GCC, Clang and Visual Studio compile a file named *.cxx as C++
class counter
{
public:
  int value;
  counter() : value(0)
  {
  }
  void increment(int &by)
  {
    value += by;
  }
};

int main()
{
  counter c;
  int one = 1;
  c.increment(one);
  __CPROVER_assert(c.value == 1, "C++ code was compiled");
  return 0;
}
