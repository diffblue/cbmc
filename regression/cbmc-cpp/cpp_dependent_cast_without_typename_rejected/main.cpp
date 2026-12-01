template <class T>
int g(int i)
{
  // N5008 [temp.res.general]/4-5: without `typename', T::x denotes no type
  // here, so this is a difference
  return (T::x)-i;
}

struct Foo
{
  typedef int x;
};

int main()
{
  // ill-formed: Foo::x is a type
  return g<Foo>(2);
}
