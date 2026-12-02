// Member function templates constrained by trailing requires-clauses are
// ordered by subsumption.
template <class T>
concept Small = sizeof(T) <= 4;
template <class T>
concept Tiny = Small<T> && sizeof(T) <= 1;
// A redeclaration repeats the trailing requires-clause.
template <class T>
int d(T)
  requires Small<T>;
template <class T>
int d(T)
  requires Small<T>
{
  return 5;
}
struct S
{
  template <class T>
  int g(T)
    requires Small<T>
  {
    return 1;
  }
  template <class T>
  int g(T)
    requires Tiny<T>
  {
    return 2;
  }
};
int main()
{
  S s;
  __CPROVER_assert(s.g('a') == 2, "member: trailing requires-clause");
  __CPROVER_assert(s.g(0) == 1, "member: only Small");
  __CPROVER_assert(d(0) == 5, "redeclaration");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
