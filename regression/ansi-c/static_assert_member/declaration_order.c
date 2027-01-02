struct S
{
  // struct T is still incomplete here, it is completed by the next member
  _Static_assert(sizeof(struct T) == sizeof(int), "struct T is incomplete");
  struct T
  {
    int a;
  } t;
};

int main(void)
{
  struct S s;
  s.t.a = 0;
  return s.t.a;
}
