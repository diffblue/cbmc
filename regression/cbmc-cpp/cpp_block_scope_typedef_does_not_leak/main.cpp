template <class C>
void helper()
{
  // a typedef-name in block scope ([basic.scope.block]/1)
  typedef C char_type;
  char_type c = char_type();
  (void)c;
}

struct base
{
  int w;
};

struct plus_one : base
{
  explicit plus_one(int t) : base{t + 1}
  {
  }
};

struct pair_of
{
  int a, b;
  pair_of(int x, base y) : a(x), b(y.w)
  {
  }
};

int main()
{
  helper<char>();
  int char_type = 4;
  // an object with two arguments, not the declaration of a function
  pair_of p(char_type, plus_one(char_type));
  __CPROVER_assert(p.a == 4 && p.b == 5, "object");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
