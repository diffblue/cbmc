struct T
{
  int a;
  struct
  {
    int b;
    int c;
  };
};

struct T make(int v)
{
  struct T t;
  t.a = v - 1;
  t.b = v;
  t.c = v + 1;
  return t;
}

int sum(struct T t)
{
  return 100 * t.a + 10 * t.b + t.c;
}
