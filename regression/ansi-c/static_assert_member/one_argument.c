// C11 6.7.2.1 permits a static assertion as a member declaration, and C23
// 6.7.11 permits a static assertion without a message.

struct S
{
  int x;
  _Static_assert(sizeof(int) >= 2);
  char c;
  _Static_assert(1, "with a message");
};

union U
{
  _Static_assert(1);
  int i;
  char c;
};

struct O
{
  struct
  {
    int a;
    _Static_assert(1);
  };
  union
  {
    _Static_assert(1);
    int b;
  };
};

_Static_assert(1);

int main(void)
{
  _Static_assert(1);

  struct L
  {
    _Static_assert(1);
    int l;
  } l;

  struct S s;
  union U u;
  struct O o;
  s.x = 0;
  u.i = 0;
  o.a = 0;
  o.b = 0;
  l.l = 0;
  return s.x + u.i + o.a + o.b + l.l;
}
