// Up to C++14, ++ of a bool sets it to true.
int main()
{
  bool f = false;
  f++;
  __CPROVER_assert(f, "post-increment of a bool");
  bool g = false;
  ++g;
  ++g;
  __CPROVER_assert(g, "pre-increment of a bool");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
