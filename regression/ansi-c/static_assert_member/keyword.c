// C23 6.4.1 makes static_assert a keyword.

struct S
{
  int x;
  static_assert(sizeof(int) >= 2);
  static_assert(1, "with a message");
  char c;
};

union U
{
  static_assert(1);
  int i;
};

static_assert(1);

int main(void)
{
  static_assert(1);

  struct S s;
  union U u;
  s.x = 0;
  u.i = 0;
  return s.x + u.i;
}
