// A constinit variable cannot be initialized by reading a variable that is
// not usable in constant expressions.
int n = 3;
constinit int g = n;
int main()
{
  return g;
}
