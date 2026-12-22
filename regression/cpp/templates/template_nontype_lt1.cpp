// Non-type template arguments containing '<' must not confuse the parser
// into treating '<' as the start of nested template arguments.
template <typename T, T>
struct integral_constant
{
};

template <int _Size>
struct bitset
{
  void f()
  {
    integral_constant < bool, _Size<8>();
    integral_constant < bool, _Size<8> x;
    integral_constant<bool, (_Size < 8)>();
    integral_constant < bool, _Size<sizeof(int)>();
  }
};

int main()
{
  bitset<4> b;
  b.f();
  return 0;
}
