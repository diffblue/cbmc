// No specialization of id_sum has the type of the constructor's parameter.
template <typename T>
T id_sum(T a, T b)
{
  return a + b;
}

struct S
{
  int r;
  S(int (*fp)(int), int x) : r(fp(x))
  {
  }
};

int main()
{
  S s(&id_sum, 1);
  return s.r;
}
