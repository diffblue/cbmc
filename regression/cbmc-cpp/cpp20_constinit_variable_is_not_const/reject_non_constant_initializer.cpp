// The initializer of a constinit variable must be a constant expression.
int f()
{
  return 3;
}
constinit int g = f();
int main()
{
  return g;
}
