namespace
{
bool close(double a, double b)
{
  return a == b;
}
} // namespace
namespace N
{
namespace D
{
struct A
{
  double v;
  bool eq(double o) const;
};
bool A::eq(double o) const
{
  return close(v, o);
}
} // namespace D
} // namespace N
// declared after A::eq: not visible in its body
namespace N
{
namespace
{
bool close(double a, double b)
{
  return a != b;
}
} // namespace
} // namespace N
int main()
{
  N::D::A a{1.0};
  __CPROVER_assert(a.eq(1.0), "global unnamed namespace");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
