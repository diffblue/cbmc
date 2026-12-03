// Overloaded operators, structured bindings, offsetof, range-for, delete[]
// and pointers to members of member classes named only by pointer typedefs
template <int N>
struct O
{
  struct M
  {
    int a;
    int b;
    bool operator==(const M &o) const
    {
      return a == o.a;
    }
    int operator()(int x) const
    {
      return x + N;
    }
    int *begin()
    {
      return &a;
    }
    int *end()
    {
      return &b + 1;
    }
  };
};
typedef O<1>::M *P1;
typedef O<2>::M *P2;
typedef O<3>::M *P3;
typedef O<4>::M *P4;
typedef O<5>::M *P5;
typedef O<6>::M *P6;
alignas(8) char buf[64];
int main()
{
  P1 p1 = reinterpret_cast<P1>(buf);
  P1 q1 = reinterpret_cast<P1>(buf + 16);
  p1->b = 1;
  q1->b = 2;
  __CPROVER_assert(*p1 == *q1, "member operator");
  P2 p2 = reinterpret_cast<P2>(buf);
  __CPROVER_assert((*p2)(1) == 3, "function call operator");
  P3 p3 = reinterpret_cast<P3>(buf);
  p3->a = 5;
  p3->b = 7;
  auto [x, y] = *p3;
  __CPROVER_assert(x == 5 && y == 7, "structured binding");
  __CPROVER_assert(__builtin_offsetof(O<4>::M, b) == 4, "offsetof");
  P5 p5 = reinterpret_cast<P5>(buf);
  int sum = 0;
  for(int v : *p5)
    sum += v;
  __CPROVER_assert(sum == 12, "range for");
  P6 p6 = new O<6>::M[2];
  delete[] p6;
  int O<7>::M::*pm = &O<7>::M::b;
  O<7>::M m7{1, 2};
  __CPROVER_assert(m7.*pm == 2, "pointer to member");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
