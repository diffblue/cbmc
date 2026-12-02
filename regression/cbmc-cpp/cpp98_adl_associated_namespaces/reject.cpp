// The global namespace is not associated with n::R: ordinary lookup finds
// m::f, which hides ::f, and argument-dependent lookup does not add it.
namespace n
{
struct R
{
};
} // namespace n
int f(const n::R &)
{
  return 1;
}
namespace m
{
int f(int x)
{
  return x;
}
int g()
{
  n::R r;
  return f(r);
}
} // namespace m
int main()
{
  return m::g();
}
