// T{...} with a reference type T binds an invented reference and designates
// its object.
template <typename A, typename B>
struct same
{
  static const bool value = false;
};
template <typename A>
struct same<A, A>
{
  static const bool value = true;
};
struct P
{
  int a, b;
};
int main()
{
  using R = const int &;
  int i = 3;
  int x = R{i};
  __CPROVER_assert(x == 3, "R{i} reads i");
  __CPROVER_assert(
    same<decltype(R{i}), const int &>::value, "decltype(R{i}) is const int &");
  using X = int &&;
  __CPROVER_assert(
    same<decltype(X{7}), int &&>::value, "decltype(X{7}) is int &&");
  __CPROVER_assert(X{7} == 7, "X{7} is 7");
  using CP = const P &;
  __CPROVER_assert(CP{1, 2}.b == 2, "CP{1, 2} binds to a temporary");
  using D = const double &;
  __CPROVER_assert(D{2} == 2.0, "D{2} binds to a converted temporary");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
