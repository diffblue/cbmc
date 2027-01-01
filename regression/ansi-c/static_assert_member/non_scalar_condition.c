struct T
{
  int x;
};

struct S
{
  int a;
  _Static_assert((struct T){1}, "a struct is not a scalar");
};

int main(void)
{
  struct S s;
  s.a = 0;
  return s.a;
}
