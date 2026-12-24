// A constexpr object of a class type whose member functions, member types
// and static data members are declared BEFORE or between its non-static
// data members: `constexpr S s; static_assert(s.a == 3)' for
// `struct S { int f(); int a = 3; }'.  Only the non-static data members
// hold the object's value; reading them, and calling constexpr member
// functions that read them, are constant expressions ([expr.const]).  P
// declares its constexpr constructor before its data member.
extern "C" void __CPROVER_assert(bool, const char *);

struct S
{
  int f() const
  {
    return 1;
  }
  using type = int;
  static const int k = 9;
  int a = 3;
  constexpr int g() const
  {
    return a;
  }
  int b = 4;
  constexpr int h() const
  {
    return b;
  }
};
constexpr S s;
static_assert(s.a == 3, "member after a method");
static_assert(s.b == 4, "second member");
static_assert(s.g() == 3 && s.h() == 4, "member functions reading them");

struct P
{
  constexpr P(int x) : v(x)
  {
  }
  constexpr int twice() const
  {
    return 2 * v;
  }
  int v;
};
constexpr P p(21);
static_assert(p.v == 21 && p.twice() == 42, "constructor before member");

int main()
{
  __CPROVER_assert(s.a + s.b == 7 && p.v == 21, "run time");
  __CPROVER_assert(s.b == 3, "WRONG (must FAIL)");
}
