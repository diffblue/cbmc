// N5008 [temp.inst]/3: instantiating my_template<char>, which the base
// clause below requires to be complete, instantiates the declarations of
// its members, and `typename T::nested x' cannot be formed for T = char:
// the program is ill-formed (g++ 13: "'char' is not a class, struct, or
// union type").
template <typename T>
class my_template
{
public:
  typename T::nested x;
};

class messaget
{
public:
  void set_value(int x)
  {
    value = x;
  }

  class inner : public my_template<char>
  {
  };

protected:
  int value;
};

int main()
{
  messaget m;
  m.set_value(42);
  return 0;
}
