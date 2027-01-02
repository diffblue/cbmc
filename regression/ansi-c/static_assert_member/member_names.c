// member_names_other.c declares struct S and struct P without the static
// assertions.
struct S
{
  _Static_assert(1, "before an anonymous member");
  struct
  {
    int a;
  };
};

struct P
{
  char c;
  _Static_assert(1, "before a member that follows padding");
  int i;
};

struct S s;
struct P p;

int get_a(void)
{
  return s.a;
}

int get_i(void)
{
  return p.i;
}
