struct Point
{
  int x, y;
  constexpr Point(int a, int b) : x(a), y(b)
  {
  }
  constexpr int sum() const
  {
    return x + y;
  }
};

int main()
{
  constexpr Point p(3, 4);
  __CPROVER_assert(p.sum() == 7, "constexpr class");
  __CPROVER_assert(p.sum() != 7, "WRONG (must FAIL)");
  return 0;
}
