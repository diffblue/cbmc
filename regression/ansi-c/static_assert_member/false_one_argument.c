struct S
{
  int x;
  _Static_assert(sizeof(int) == 0);
  char c;
};

int main(void)
{
  struct S s;
  s.x = 0;
  return s.x;
}
