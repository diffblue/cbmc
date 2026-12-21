// Structured binding declarations ([dcl.struct.bind]) of a class object, by
// value and by reference
struct S
{
  int a;
  double b;
};
int main()
{
  S s{42, 3.14};
  auto [x, y] = s;
  auto &[p, q] = s;
  return 0;
}
