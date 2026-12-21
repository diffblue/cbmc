// N5008 [over.match.oper]/3, [expr.assign]/6: there is no built-in compound
// assignment for a class type; `a %= b' on an object of a non-POD class type
// calls the overloaded operator%=.

struct BigNum
{
  int v;

  // Non-POD: user-declared destructor.
  ~BigNum()
  {
  }

  BigNum &operator%=(const BigNum &rhs)
  {
    v %= rhs.v;
    return *this;
  }
};

int main()
{
  BigNum a;
  a.v = 17;
  BigNum b;
  b.v = 5;

  a %= b;
  __CPROVER_assert(a.v == 2, "17 %= 5 leaves 2");

  return 0;
}
