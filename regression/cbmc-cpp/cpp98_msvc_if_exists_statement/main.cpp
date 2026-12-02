// Visual C++'s __if_exists and __if_not_exists statements (check natively with
// clang++ -fms-extensions).
int present = 1;

struct S
{
  static int member;
  void f(int);
  void f(double);
};
int S::member = 2;

namespace N
{
int in_n = 3;
}

template <class T>
int probe()
{
  int r = 0;
  __if_exists(T::member)
  {
    r = T::member;
  }
  __if_not_exists(T::member)
  {
    r = -1;
  }
  return r;
}

struct E
{
};

int main()
{
  int r = 0;
  __if_exists(present)
  {
    r = 1;
  }
  __if_not_exists(absent)
  {
    r += 2;
  }
  __CPROVER_assert(r == 3, "__if_exists statements");

  // the statements of the other one are not compiled
  __if_exists(absent)
  {
    r = undeclared_function();
  }
  __if_not_exists(present)
  {
    r = undeclared_variable;
  }
  __CPROVER_assert(r == 3, "skipped statements");

  // qualified names, overloaded functions, namespace members
  int q = 0;
  __if_exists(S::member)
  {
    q += 1;
  }
  __if_exists(S::f)
  {
    q += 10;
  }
  __if_exists(N::in_n)
  {
    q += 100;
  }
  __if_not_exists(S::absent)
  {
    q += 1000;
  }
  __CPROVER_assert(q == 1111, "qualified names");

  // names that depend on a template parameter
  __CPROVER_assert(probe<S>() == 2 && probe<E>() == -1, "dependent names");

  // the braces make no block
  __if_exists(present)
  {
    int declared_inside = 4;
  }
  __CPROVER_assert(declared_inside == 4, "declaration visible after");

  __CPROVER_assert(false, "WRONG (must FAIL)");
}
