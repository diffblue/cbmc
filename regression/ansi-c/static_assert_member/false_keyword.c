struct O
{
  struct
  {
    int a;
    static_assert(sizeof(int) == 0);
  };
};

int main(void)
{
  struct O o;
  o.a = 0;
  return o.a;
}
