struct M
{
  int from_const_ref = 0;
  int from_rvalue_ref = 0;
  int &operator[](const long long &)
  {
    return from_const_ref;
  }
  int &operator[](long long &&)
  {
    return from_rvalue_ref;
  }
};

M m;

void f(const long long w)
{
  // the lvalue binds to `const long long &' only
  m[w] += 1;
  // the prvalues, of type long long ([expr.type]/2), are better matched by
  // `long long &&' ([over.ics.rank]/3.2.3)
  m[-w] += 1;
  m[+w] += 1;
  m[~w] += 1;
}

int main()
{
  f(3);
  __CPROVER_assert(m.from_const_ref == 1, "lvalue");
  __CPROVER_assert(m.from_rvalue_ref == 3, "prvalues");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
