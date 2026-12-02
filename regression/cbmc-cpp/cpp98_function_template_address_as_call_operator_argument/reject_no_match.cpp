// No specialization of id_mul has the type of operator()'s parameter.
template <typename T>
T id_mul(T a, T b)
{
  return a * b;
}

struct F
{
  int operator()(long (*fp)(long)) const
  {
    return (int)fp(3);
  }
};

int main()
{
  F f;
  return f(&id_mul);
}
