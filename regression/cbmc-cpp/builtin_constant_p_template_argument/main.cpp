// A template argument is a constant expression, in which __builtin_constant_p
// gives the front end's answer.
const int k = 3;
int g;

template <int N>
struct T
{
  static const int v = N;
};

int main()
{
  __CPROVER_assert(T<__builtin_constant_p(k)>::v == 1, "k");
  __CPROVER_assert(T<__builtin_constant_p(g)>::v == 0, "g");
  return 0;
}
