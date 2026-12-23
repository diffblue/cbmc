extern "C" void __CPROVER_assert(bool, const char *);
// The well-formed counterpart of
// cpp17_member_of_an_instantiation_that_cannot_be_formed: N5008 [temp.inst]/3,
// instantiating my_template<S>, which the base clause below requires to be
// complete, instantiates the declaration of `typename T::nested x', which
// names int for T = S.
template <typename T>
class my_template
{
public:
  typename T::nested x;
};

struct S
{
  typedef int nested;
};

class messaget
{
public:
  void set_value(int x)
  {
    value = x;
  }
  int get_value() const
  {
    return value;
  }

  class inner : public my_template<S>
  {
  };

protected:
  int value;
};

int main()
{
  messaget m;
  m.set_value(42);
  messaget::inner i;
  i.x = 7;
  __CPROVER_assert(m.get_value() == 42, "member of the enclosing class");
  __CPROVER_assert(i.x == 7, "member of the instantiated base");
  __CPROVER_assert(i.x != 7, "WRONG (must FAIL)");
  return 0;
}
