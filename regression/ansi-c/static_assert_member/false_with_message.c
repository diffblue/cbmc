union U
{
  int i;
  char c;
  _Static_assert(sizeof(int) == 0, "union member");
};

int main(void)
{
  union U u;
  u.i = 0;
  return u.i;
}
